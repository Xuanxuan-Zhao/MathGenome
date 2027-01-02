import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Adhesive.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FamilyExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OrderedFamilies

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open scoped Simplicial
namespace IndexGeometry.TOP08.FamilyExtension
open Ordered Extension
set_option backward.isDefEq.respectTransparency false

theorem realization : Realization := by
  intro r
  obtain ⟨U,hU⟩ := classifies r
  obtain ⟨E,p,hp,e⟩ := projection r _ U
  exact ⟨E,p,hp,U,hU,e⟩

variable {A B X Y Z : Base}

private lemma orderExtension {α β γ δ : Type 1} (u : α → β) (p : γ → α)
    (q : δ → β) (j : γ → δ) (hj : Function.Injective j)
    (w : ∀ x, q (j x) = u (p x))
    (pb : ∀ a z, q z = u a → ∃ x, p x = a ∧ j x = z)
    (s : γ → γ → Prop) (hs : ∀ a, IsWellOrder {x // p x = a} (fun x y => s x.val y.val)) :
    ∃ t : δ → δ → Prop, (∀ b, IsWellOrder {z // q z = b} (fun x y => t x.val y.val)) ∧
      ∀ x y, p x = p y → (t (j x) (j y) ↔ s x y) := by
  classical
  let t : δ → δ → Prop := fun z v =>
    if q z ∈ Set.range u then ∃ x y, j x = z ∧ j y = v ∧ s x y
    else WellOrderingRel z v
  refine ⟨t, ?_, ?_⟩
  · intro b
    by_cases h : b ∈ Set.range u
    · obtain ⟨a,rfl⟩ := h
      choose k hk lk using fun z : {z // q z = u a} => pb a z.val z.property
      let l : {z // q z = u a} → {x // p x = a} := fun z => ⟨k z, hk z⟩
      have hl : Function.Injective l := by
        intro z v e
        apply Subtype.ext
        rw [← lk z, ← lk v]
        exact congrArg j (congrArg Subtype.val e)
      have eq : (fun x y : {z // q z = u a} => t x.val y.val) =
          fun x y => s (l x).val (l y).val := by
        funext x y
        dsimp [t,l]
        rw [ite_eq_left (show q x.val ∈ Set.range u from ⟨a,x.property.symm⟩)]
        apply propext
        constructor
        · rintro ⟨m,n,hm,hn,h⟩
          rwa [← hj (hm.trans (lk x).symm), ← hj (hn.trans (lk y).symm)]
        · exact fun h => ⟨_,_,lk x,lk y,h⟩
      rw [eq]
      let := hs a
      exact hl.isWellOrder (fun x y => s x.val y.val)
    · have eq : (fun x y : {z // q z = b} => t x.val y.val) =
          fun x y => WellOrderingRel x.val y.val := by
        funext x y
        dsimp [t]
        rw [ite_eq_right (by rwa [x.property])]
      rw [eq]
      exact Subtype.val_injective.isWellOrder WellOrderingRel
  · intro x y _
    dsimp [t]
    rw [ite_eq_left (show q (j x) ∈ Set.range u from ⟨_,(w x).symm⟩)]
    simp [hj.eq_iff]

theorem extendOrders {u : A ⟶ B} [Mono u] {p : X ⟶ A} {q : Y ⟶ B}
    {j : X ⟶ Y} (h : IsPullback p j u q) (o : LiftOrders p) :
    ∃ t : LiftOrders q, ∀ i x y, p.app i x = p.app i y →
      (t.lt i (j.app i x) (j.app i y) ↔ o.lt i x y) := by
  have : Mono j := h.mono_snd_of_mono
  have pb (i : C) (a : A.obj i) (z : Y.obj i) (w : q.app i z = u.app i a) :
      ∃ x, p.app i x = a ∧ j.app i x = z := by
    have he : yonedaEquiv.symm a ≫ u = yonedaEquiv.symm z ≫ q := by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, w]
    let b := h.lift _ _ he
    refine ⟨yonedaEquiv b, ?_, ?_⟩
    · change yonedaEquiv (b ≫ p) = a
      rw [show b ≫ p = _ from h.lift_fst _ _ he, Equiv.apply_symm_apply]
    · change yonedaEquiv (b ≫ j) = z
      rw [show b ≫ j = _ from h.lift_snd _ _ he, Equiv.apply_symm_apply]
  choose t ht st using fun i => orderExtension (u.app i) (p.app i) (q.app i) (j.app i)
    ((CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (j.app i)))
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app h.w.symm i) x)
    (pb i) (o.lt i) (o.wo i)
  exact ⟨⟨t,ht⟩,st⟩

private lemma equivPre {e : Y ⟶ Z} (h : Extension.Equivalence e) (i : X ≅ Y) :
    Extension.Equivalence (i.hom ≫ e) := by
  obtain ⟨d,⟨H⟩,⟨K⟩⟩ := h
  refine ⟨d ≫ i.inv, ⟨?_⟩, ?_⟩
  · refine ⟨i.hom ▷ Δ[1] ≫ H.h ≫ i.inv, ?_, ?_, ?_⟩
    · change _ = (i.hom ≫ e) ≫ d ≫ i.inv
      rw [← Category.assoc, ι₀_comp, Category.assoc, H.h₀_assoc, Category.assoc, Category.assoc]
    · change _ = 𝟙 X
      rw [← Category.assoc, ι₁_comp, Category.assoc, H.h₁_assoc, Category.id_comp, Iso.hom_inv_id]
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro z
      exact False.elim z.1.property
  · simpa using (show Nonempty (SSet.Homotopy (d ≫ e) (𝟙 Z)) from ⟨K⟩)

variable {r : Rank} {E : Base} {π : E ⟶ Ordered.BG r}
  {f g : B ⟶ Ordered.BG r}

theorem comparisonRestrict {e : Comp π f} (he : IsComparison e g) (u : A ⟶ B) :
    IsComparison (restrictComp e u) (u ≫ g) := by
  obtain ⟨w,h⟩ := he
  refine ⟨?_, fun a => ?_⟩
  · simp [restrictComp, incl, w]
  · let i : pullback a (pullback.fst (u ≫ f) π) ≅ pullback (a ≫ u) (pullback.fst f π) :=
      pullbackRightPullbackFstIso (u ≫ f) π a ≪≫
      (pullbackRightPullbackFstIso f π (a ≫ u)).symm
    have e₁ : i.hom ≫ pullback.fst (a ≫ u) (pullback.fst f π) =
        pullback.fst a (pullback.fst (u ≫ f) π) := by
      simp [i]
      exact pullbackRightPullbackFstIso_hom_fst (u ≫ f) π a
    have e₂ : i.hom ≫ pullback.snd (a ≫ u) (pullback.fst f π) =
        pullback.snd a (pullback.fst (u ≫ f) π) ≫ incl π u rfl := by
      apply pullback.hom_ext
      · simp [i,incl]
        exact (pullbackRightPullbackFstIso_hom_fst_assoc (u ≫ f) π a (a ≫ u)).trans (by rw [← Category.assoc, pullback.condition, Category.assoc])
      · simp [i,incl]
        exact pullbackRightPullbackFstIso_hom_snd (u ≫ f) π a
    have hh := equivPre (h (a ≫ u)) i
    apply (show ∀ {b c : pullback a (pullback.fst (u ≫ f) π) ⟶ pullback ((a ≫ u) ≫ g) π},
        Extension.Equivalence b → c = b → Extension.Equivalence c from
        fun h e => e.symm ▸ h) hh
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, e₁]
    · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) e₂.symm |>.trans
        (Category.assoc _ _ _))

theorem comparisonIncl {e : Comp π f} (he : IsComparison e g) (u : A ⟶ B)
    {b c : A ⟶ Ordered.BG r} (h : u ≫ f = b) (k : u ≫ g = c) :
    IsComparison (incl π u h ≫ e) c := by
  subst b c
  exact comparisonRestrict he u

theorem comparisonBottom (P : Track f g) {t : Comp π P.map} (ht : Transport P t) :
    IsComparison (bottom P t) g :=
  comparisonIncl ht.1 ι₀ P.start (by rw [← Category.assoc, ι₀_fst, Category.id_comp])

private abbrev two : Base := (Functor.const C).obj (ULift.{1} (Fin 2))

private def ends : two ⟶ Δ[1] where
  app i := ↾fun b => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ b.down)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro b
    rfl

private instance : Mono ends := by
  rw [NatTrans.mono_iff_mono_app]
  intro i
  rw [CategoryTheory.mono_iff_injective]
  intro a b e
  exact ULift.ext (congrArg (fun t : (Δ[1] : Base).obj i => stdSimplex.asOrderHom t 0) e)

private def endpoint (i : Fin 2) : X ⟶ X ⊗ two where
  app _ := ↾fun x => (x, ULift.up i)
  naturality _ _ _ := rfl

private lemma ends_ext {s t : X ⊗ two ⟶ Y}
    (h : endpoint 0 ≫ s = endpoint 0 ≫ t) (k : endpoint 1 ≫ s = endpoint 1 ≫ t) : s = t := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  rintro ⟨x,⟨b⟩⟩
  fin_cases b
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h i) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app k i) x

private def both (s t : X ⟶ Y) : X ⊗ two ⟶ Y where
  app i := ↾fun x => if x.2.down = 0 then s.app i x.1 else t.app i x.1
  naturality i j g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,⟨b⟩⟩
    fin_cases b
    · exact s.naturality_apply g x
    · exact t.naturality_apply g x

private lemma prismLift {i : A ⟶ X} {j : B ⟶ Z} {p : E ⟶ Y}
    (q : (curriedTensor Base).PushoutObjObj i j) (hp : HasLiftingProperty q.ι p)
    (a : X ⊗ B ⟶ E) (b : A ⊗ Z ⟶ E) (c : X ⊗ Z ⟶ Y)
    (h : i ▷ B ≫ a = A ◁ j ≫ b) (ha : a ≫ p = X ◁ j ≫ c)
    (hb : b ≫ p = i ▷ Z ≫ c) :
    ∃ d : X ⊗ Z ⟶ E, X ◁ j ≫ d = a ∧ i ▷ Z ≫ d = b ∧ d ≫ p = c := by
  have sq : CommSq (q.isPushout.desc a b h) q.ι p c := by
    constructor
    apply q.hom_ext
    · rw [q.inl_ι_assoc, q.isPushout.inl_desc_assoc]
      exact ha
    · rw [q.inr_ι_assoc, q.isPushout.inr_desc_assoc]
      exact hb
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · exact (q.inl_ι_assoc sq.lift).symm.trans (by rw [sq.fac_left, q.isPushout.inl_desc])
  · exact (q.inr_ι_assoc sq.lift).symm.trans (by rw [sq.fac_left, q.isPushout.inr_desc])

theorem relativeLift {i : A ⟶ X} (hi : anodyneExtensions i) {p : E ⟶ Y}
    (hp : Fibration p) {s t : X ⟶ E} {b : X ⟶ Y}
    (hs : s ≫ p = b) (ht : t ≫ p = b) (he : i ≫ s = i ≫ t) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = s ∧ ι₁ ≫ H = t ∧
      H ≫ p = fst _ _ ≫ b ∧ i ▷ Δ[1] ≫ H = fst _ _ ≫ i ≫ s := by
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) i ends
  have hl := anodyneExtensions_pushoutObjObjι' q hi p
    ((HomotopicalAlgebra.fibration_iff p).mp hp)
  obtain ⟨H,h,k,l⟩ := prismLift q hl (both s t) (fst _ _ ≫ i ≫ s)
    (fst _ _ ≫ b) (by apply ends_ext; rfl; exact he.symm)
    (by apply ends_ext; exact hs; exact ht)
    (by rw [Category.assoc, Category.assoc, hs, whiskerRight_fst_assoc])
  exact ⟨H, congrArg (endpoint 0 ≫ ·) h, congrArg (endpoint 1 ≫ ·) h,l,k⟩

theorem transportUnique (hπ : Fibration π) (P : Track f g)
    (hi : anodyneExtensions (incl π ι₁ P.finish))
    (t d : Comp π P.map) (ht : Transport P t) (hd : Transport P d) :
    Rel t d (fst _ _ ≫ g) (incl π ι₁ P.finish) :=
  relativeLift hi hπ ht.1.choose hd.1.choose (ht.2.trans hd.2.symm)

private def vertex (b : Fin 2) : (Δ[0] : Base) ⟶ Δ[1] where
  app i := ↾fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ b)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private lemma vertex_anodyne (b : Fin 2) : anodyneExtensions (vertex b) := by
  let H : (Δ[1] : Base).Subcomplex := Λ[1,b]
  let v : (H : Base) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have w : v ≫ vertex b = H.ι := by
    apply NatTrans.ext
    funext m
    obtain ⟨⟨m⟩⟩ := m
    apply ConcreteCategory.hom_ext
    rintro ⟨x,hx⟩
    obtain ⟨j,hj,h⟩ := (mem_horn_iff_notMem_range x b).mp hx
    apply SSet.stdSimplex.ext
    intro k
    change b = x k
    have hn : x k ≠ j := fun e => h ⟨k,e⟩
    omega
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, j ≠ b := by
    fin_cases b
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  let l : (Δ[0] : Base) ⟶ (H : Base) := horn.ι b j hj
  have lv : l ≫ v = 𝟙 _ := stdSimplex.ext₀
  intro E Y p hp
  have : HasLiftingProperty H.ι p := anodyneExtensions.horn_ι b p hp
  constructor
  intro a c sq
  have sq' : CommSq (v ≫ a) H.ι p c := ⟨by
    rw [Category.assoc,sq.w,← Category.assoc,w]⟩
  refine ⟨⟨sq'.lift,?_,sq'.fac_right⟩⟩
  calc
    _ = l ≫ (v ≫ vertex b) ≫ sq'.lift := by rw [Category.assoc,← Category.assoc,lv,Category.id_comp]
    _ = _ := by rw [w,sq'.fac_left,← Category.assoc,lv,Category.id_comp]

private def atZero : X ⟶ X ⊗ Δ[0] :=
  CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from _)

theorem liftFromStart {i : A ⟶ X} [Mono i] {p : E ⟶ Y} (hp : Fibration p)
    (s : X ⟶ E) (b : A ⊗ Δ[1] ⟶ E) (c : X ⊗ Δ[1] ⟶ Y)
    (h : i ≫ s = ι₀ ≫ b) (hs : s ≫ p = ι₀ ≫ c) (hb : b ≫ p = i ▷ Δ[1] ≫ c) :
    ∃ d : X ⊗ Δ[1] ⟶ E, ι₀ ≫ d = s ∧ i ▷ Δ[1] ≫ d = b ∧ d ≫ p = c := by
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) i (vertex 0)
  have hl := anodyneExtensions_pushoutObjObjι q (vertex_anodyne 0) p
    ((HomotopicalAlgebra.fibration_iff p).mp hp)
  obtain ⟨d,e,k,l⟩ := prismLift q hl (fst _ _ ≫ s) b c
    (by rw [whiskerRight_fst_assoc,h]; rfl)
    (by rw [Category.assoc,hs]; rfl) hb
  exact ⟨d,congrArg (atZero ≫ ·) e,k,l⟩

theorem anodyneOfContraction (i : A ⟶ X) [Mono i] (r : X ⟶ A)
    (h : i ≫ r = 𝟙 A) (H : X ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = 𝟙 X) (h₁ : ι₁ ≫ H = r ≫ i)
    (rel : i ▷ Δ[1] ≫ H = fst _ _ ≫ i) : anodyneExtensions i := by
  intro E Y p hp
  constructor
  intro a c sq
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) i (vertex 1)
  have hl := anodyneExtensions_pushoutObjObjι q (vertex_anodyne 1) p hp
  obtain ⟨d,_,k,l⟩ := prismLift q hl (fst _ _ ≫ r ≫ a) (fst _ _ ≫ a) (H ≫ c)
    (by rw [whiskerRight_fst_assoc,← Category.assoc i,h,Category.id_comp]; rfl)
    (by rw [Category.assoc,Category.assoc,sq.w,← Category.assoc r,← h₁]; rfl)
    (by rw [Category.assoc,sq.w,← Category.assoc (i ▷ _),rel,Category.assoc])
  refine ⟨⟨ι₀ ≫ d, ?_, ?_⟩⟩
  · rw [← Category.assoc,← ι₀_comp,Category.assoc,k,← Category.assoc,ι₀_fst,Category.id_comp]
  · rw [Category.assoc,l,← Category.assoc,h₀,Category.id_comp]

private def contract (B : Base) : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ B ⊗ Δ[1] where
  app m := ↾fun x => (x.1.1, stdSimplex.objMk
    (stdSimplex.asOrderHom x.1.2 ⊔ stdSimplex.asOrderHom x.2))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private lemma contract_start : (ι₀ : B ⊗ Δ[1] ⟶ _) ≫ contract B = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  obtain ⟨⟨m⟩⟩ := m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t⟩
  apply Prod.ext
  · rfl
  apply SSet.stdSimplex.ext
  intro k
  change max (t k) 0 = t k
  exact (show ∀ z : Fin 2, max z 0 = z by decide) _

private lemma contract_finish : (ι₁ : B ⊗ Δ[1] ⟶ _) ≫ contract B = fst _ _ ≫ ι₁ := by
  apply NatTrans.ext
  funext m
  obtain ⟨⟨m⟩⟩ := m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t⟩
  apply Prod.ext
  · rfl
  apply SSet.stdSimplex.ext
  intro k
  change max (t k) 1 = 1
  exact (show ∀ z : Fin 2, max z 1 = 1 by decide) _

private lemma contract_fixed : (ι₁ : B ⟶ _) ▷ Δ[1] ≫ contract B = fst _ _ ≫ ι₁ := by
  apply NatTrans.ext
  funext m
  obtain ⟨⟨m⟩⟩ := m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t⟩
  apply Prod.ext
  · rfl
  apply SSet.stdSimplex.ext
  intro k
  change max 1 (t k) = 1
  exact (show ∀ z : Fin 2, max 1 z = 1 by decide) _

theorem pullbackTop {a : A ⟶ B} {i : A ⟶ X} {p : X ⟶ B ⊗ Δ[1]}
    (sq : IsPullback a i ι₁ p) (hp : Fibration p) : anodyneExtensions i := by
  have : Mono (ι₁ : B ⟶ B ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst B)
  have : Mono i := sq.mono_snd_of_mono
  obtain ⟨H,h₀,rel,e⟩ := liftFromStart (i := i) hp (𝟙 X) (fst _ _ ≫ i)
    (p ▷ Δ[1] ≫ contract B)
    (by rw [Category.comp_id,← Category.assoc,ι₀_fst,Category.id_comp])
    (by rw [Category.id_comp,← Category.assoc,ι₀_comp,Category.assoc,contract_start,Category.comp_id])
    (by rw [Category.assoc,← sq.w,← Category.assoc (i ▷ _),← comp_whiskerRight,
          ← sq.w,comp_whiskerRight,Category.assoc,contract_fixed,whiskerRight_fst_assoc])
  have w : (p ≫ fst _ _) ≫ ι₁ = (ι₁ ≫ H) ≫ p := by
    rw [Category.assoc,Category.assoc,e,← Category.assoc ι₁,ι₁_comp,Category.assoc,contract_finish]
  let d := sq.lift _ _ w
  have hd : d ≫ i = ι₁ ≫ H := sq.lift_snd _ _ _
  refine anodyneOfContraction i d ?_ H h₀ hd.symm rel
  rw [← cancel_mono i,Category.assoc,hd,← Category.assoc,← ι₁_comp,Category.assoc,rel,
    ← Category.assoc,ι₁_fst,Category.id_comp]

theorem inclPullback {b : A ⟶ Ordered.BG r} (u : A ⟶ B) (h : u ≫ f = b) :
    IsPullback (pullback.fst b π) (incl π u h) u (pullback.fst f π) := by
  subst b
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback f π)
  · rw [incl,pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  · rw [incl,pullback.lift_fst]

theorem topAnodyne (hπ : Fibration π) (P : Track f g) :
    anodyneExtensions (incl π ι₁ P.finish) :=
  pullbackTop (inclPullback ι₁ P.finish) (by
    rw [SSet.modelCategoryQuillen.fibration_iff] at hπ ⊢
    intro V W j hj
    have := hπ j hj
    infer_instance)

theorem transportsUnique (hπ : Fibration π) (P : Track f g)
    (t d : Comp π P.map) (ht : Transport P t) (hd : Transport P d) :
    Rel t d (fst _ _ ≫ g) (incl π ι₁ P.finish) :=
  transportUnique hπ P (topAnodyne hπ P) t d ht hd

theorem existsTopMap (hπ : Fibration π) (P : Track f g) :
    ∃ t : Comp π P.map, t ≫ π = pullback.fst P.map π ≫ fst _ _ ≫ g ∧
      incl π ι₁ P.finish ≫ t = pullback.snd g π := by
  have := topAnodyne hπ P π ((HomotopicalAlgebra.fibration_iff π).mp hπ)
  have sq : CommSq (pullback.snd g π) (incl π ι₁ P.finish) π
      (pullback.fst P.map π ≫ fst _ _ ≫ g) := by
    constructor
    rw [incl,pullback.lift_fst_assoc,Category.assoc,← Category.assoc ι₁,
      ι₁_fst,Category.id_comp,pullback.condition]
  exact ⟨sq.lift,sq.fac_right,sq.fac_left⟩

/-- The final inverse construction for a mapping-path factorization. The
endpoint map only needs lifting against simplex boundaries. -/
theorem inverseOfFactorization (p : X ⟶ B) (q : Y ⟶ B) (e : X ⟶ Y)
    (i : X ⟶ Z) (k : Z ⟶ X) (v : Z ⟶ Y) (hi : i ≫ k = 𝟙 X)
    (he : i ≫ v = e) (hk : k ≫ p = v ≫ q)
    (path : OverHomotopy (v ≫ q) q (k ≫ e) v) (hv : I.rlp v) :
    ∃ d : Y ⟶ X, d ≫ p = q ∧ OverHomotopy p p (e ≫ d) (𝟙 X) ∧
      OverHomotopy q q (d ≫ e) (𝟙 Y) := by
  rw [← rlp_monomorphisms] at hv
  have := hv (initial.to Y) (by exact inferInstanceAs (Mono (initial.to Y)))
  have sq : CommSq (initial.to Z) (initial.to Y) v (𝟙 Y) := ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have h : s ≫ v = 𝟙 Y := sq.fac_right
  refine ⟨s ≫ k, by rw [Category.assoc,hk,← Category.assoc,h,Category.id_comp],?_,?_⟩
  · have hm : Mono (X ◁ ends) := by
      rw [NatTrans.mono_iff_mono_app]
      intro m
      rw [CategoryTheory.mono_iff_injective]
      intro a b e
      apply Prod.ext
      · exact congrArg (fun x : (X ⊗ Δ[1]).obj m => x.1) e
      · exact (CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (ends.app m)) (congrArg Prod.snd e)
    have := hv (X ◁ ends) hm
    have sq' : CommSq (both (e ≫ s) i) (X ◁ ends) v (fst _ _ ≫ e) := by
      constructor
      apply ends_ext
      · change (e ≫ s) ≫ v = e
        rw [Category.assoc,h,Category.comp_id]
      · exact he
    let L := sq'.lift
    have hL : X ◁ ends ≫ L = both (e ≫ s) i := sq'.fac_left
    have h₀ : ι₀ ≫ L = e ≫ s := congrArg (endpoint 0 ≫ ·) hL
    have h₁ : ι₁ ≫ L = i := congrArg (endpoint 1 ≫ ·) hL
    have hvL : L ≫ v = fst _ _ ≫ e := sq'.fac_right
    have w : e ≫ q = p := by rw [← he,Category.assoc,← hk,← Category.assoc,hi,Category.id_comp]
    exact ⟨L ≫ k, by rw [← Category.assoc,h₀,Category.assoc],
      by rw [← Category.assoc,h₁,hi],
      by rw [Category.assoc,hk,← Category.assoc,hvL,Category.assoc,w]⟩
  · obtain ⟨P,a,b,c⟩ := path
    exact ⟨s ▷ Δ[1] ≫ P,
      by rw [← Category.assoc,ι₀_comp,Category.assoc,a,Category.assoc],
      by rw [← Category.assoc,ι₁_comp,Category.assoc,b,h],
      by rw [Category.assoc,c,whiskerRight_fst_assoc,← Category.assoc s,h,Category.id_comp]⟩

private lemma topCylinder (X : Base) : anodyneExtensions (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  have : Mono (ι₁ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst X)
  exact anodyneOfContraction _ _ (ι₁_fst X) (contract X) contract_start contract_finish contract_fixed

theorem reverseLift (hπ : Fibration π) (P : Track f g) :
    ∃ s : pullback g π ⊗ Δ[1] ⟶ E, ι₁ ≫ s = pullback.snd g π ∧
      s ≫ π = pullback.fst g π ▷ Δ[1] ≫ P.map := by
  have := topCylinder (pullback g π) π ((HomotopicalAlgebra.fibration_iff π).mp hπ)
  have sq : CommSq (pullback.snd g π) ι₁ π (pullback.fst g π ▷ Δ[1] ≫ P.map) :=
    ⟨by rw [← Category.assoc,ι₁_comp,Category.assoc,P.finish,pullback.condition]⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

private lemma pullbackFibration {p : E ⟶ Y} (hp : Fibration p) (a : X ⟶ Y) :
    Fibration (pullback.fst a p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at hp ⊢
  intro V W j hj
  have := hp j hj
  infer_instance

private lemma onFibre {p : X ⟶ B} {a : Δ[0] ⟶ B}
    {f g : pullback a p ⟶ pullback a p}
    (hf : f ≫ pullback.fst a p = pullback.fst a p)
    (hg : g ≫ pullback.fst a p = pullback.fst a p)
    (H : pullback a p ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = f ≫ pullback.snd a p)
    (h₁ : ι₁ ≫ H = g ≫ pullback.snd a p)
    (hw : H ≫ p = fst _ _ ≫ pullback.fst a p ≫ a) :
    Nonempty (SSet.Homotopy f g) := by
  let L := pullback.lift (f := a) (g := p) (fst _ _ ≫ pullback.fst a p) H
    (by rw [Category.assoc,hw])
  refine ⟨⟨L,?_,?_,?_⟩⟩
  · change ι₀ ≫ L = f
    apply pullback.hom_ext <;> simp [L,hf,h₀]
  · change ι₁ ≫ L = g
    apply pullback.hom_ext <;> simp [L,hg,h₁]
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.property

theorem fibrewiseOfInverse {u : A ⟶ B} {p : X ⟶ A} {q : Y ⟶ B} {e : X ⟶ Y}
    (he : e ≫ q = p ≫ u) (d : pullback u q ⟶ X) (hd : d ≫ p = pullback.fst u q)
    (H : OverHomotopy p p (pullback.lift p e he.symm ≫ d) (𝟙 X))
    (K : OverHomotopy (pullback.fst u q ≫ u) q (d ≫ e) (pullback.snd u q)) :
    Fibrewise u p q e := by
  refine ⟨he,fun a => ?_⟩
  let l := pullback.lift (f := a ≫ u) (g := q) (pullback.fst a p) (pullback.snd a p ≫ e)
    (by rw [Category.assoc,pullback.condition_assoc,he])
  let j := pullback.lift (f := u) (g := q) (pullback.fst (a ≫ u) q ≫ a)
    (pullback.snd (a ≫ u) q) (by rw [Category.assoc,pullback.condition])
  let k := pullback.lift (f := a) (g := p) (pullback.fst (a ≫ u) q) (j ≫ d)
    (by rw [Category.assoc,hd]; simp [j])
  have eq : l ≫ j = pullback.snd a p ≫ pullback.lift p e he.symm := by
    apply pullback.hom_ext <;> simp [l,j,pullback.condition]
  change ∃ m, Nonempty (SSet.Homotopy (l ≫ m) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (m ≫ l) (𝟙 _))
  refine ⟨k,?_,?_⟩
  · obtain ⟨h,h₀,h₁,w⟩ := H
    refine onFibre (by simp [l,k]) (by simp) (pullback.snd a p ▷ Δ[1] ≫ h) ?_ ?_ ?_
    · rw [← Category.assoc,ι₀_comp,Category.assoc,h₀,Category.assoc]
      unfold k
      rw [pullback.lift_snd,← Category.assoc l,eq,Category.assoc]
    · rw [← Category.assoc,ι₁_comp,Category.assoc,h₁,Category.id_comp,Category.comp_id]
    · rw [Category.assoc,w,whiskerRight_fst_assoc,pullback.condition]
  · obtain ⟨h,h₀,h₁,w⟩ := K
    refine onFibre (by simp [l,k]) (by simp) (j ▷ Δ[1] ≫ h) ?_ ?_ ?_
    · rw [← Category.assoc,ι₀_comp,Category.assoc,h₀]
      simp [l,k]
    · rw [← Category.assoc,ι₁_comp,Category.assoc,h₁,Category.id_comp]
      simp [j]
    · rw [Category.assoc,w,whiskerRight_fst_assoc]
      simp [j]

/-- Two fibrations with a common anodyne subobject. A comparison which
identifies the subobjects is a fibre equivalence. -/
theorem fibrewiseFromCommon {u : A ⟶ B} {p : X ⟶ A} {q : Y ⟶ B} {e : X ⟶ Y}
    (hp : Fibration p) (hq : Fibration q) (he : e ≫ q = p ≫ u)
    {i : Z ⟶ X} {j : Z ⟶ pullback u q} (hi : anodyneExtensions i)
    (hj : anodyneExtensions j) (w : i ≫ p = j ≫ pullback.fst u q)
    (v : i ≫ e = j ≫ pullback.snd u q) : Fibrewise u p q e := by
  have := hj p ((HomotopicalAlgebra.fibration_iff p).mp hp)
  have sq : CommSq i j p (pullback.fst u q) := ⟨w⟩
  let d := sq.lift
  have hd : d ≫ p = pullback.fst u q := sq.fac_right
  have dj : j ≫ d = i := sq.fac_left
  have il : i ≫ pullback.lift p e he.symm = j := by
    apply pullback.hom_ext <;> simp [w,v]
  apply fibrewiseOfInverse he d hd
  · obtain ⟨H,a,b,c,_⟩ := relativeLift hi hp
      (s := pullback.lift p e he.symm ≫ d) (t := 𝟙 X) (b := p)
      (by rw [Category.assoc,hd,pullback.lift_fst]) (Category.id_comp _)
      (by rw [← Category.assoc,il,dj,Category.comp_id])
    exact ⟨H,a,b,c⟩
  · obtain ⟨H,a,b,c,_⟩ := relativeLift hj hq
      (s := d ≫ e) (t := pullback.snd u q) (b := pullback.fst u q ≫ u)
      (by rw [Category.assoc,he,← Category.assoc,hd]) pullback.condition.symm
      (by rw [← Category.assoc,dj,v])
    exact ⟨H,a,b,c⟩

def stationary (g : B ⟶ Ordered.BG r) : Track g g :=
  ⟨fst _ _ ≫ g, by rw [← Category.assoc,ι₀_fst,Category.id_comp],
    by rw [← Category.assoc,ι₁_fst,Category.id_comp]⟩

theorem transportOfTop (hπ : Fibration π) (P : Track f g) (t : Comp π P.map)
    (w : t ≫ π = pullback.fst P.map π ≫ fst _ _ ≫ g)
    (h : incl π ι₁ P.finish ≫ t = pullback.snd g π) : Transport P t := by
  refine ⟨fibrewiseFromCommon (pullbackFibration hπ P.map) hπ w
    (topAnodyne hπ P) (topAnodyne hπ (stationary g)) ?_ ?_,h⟩
  · exact (inclPullback ι₁ P.finish).w.symm.trans (inclPullback ι₁ (stationary g).finish).w
  · rw [h]
    exact (pullback.lift_snd _ _ _).symm

theorem existsTransport (hπ : Fibration π) (P : Track f g) :
    ∃ t : Comp π P.map, Transport P t := by
  obtain ⟨t,w,h⟩ := existsTopMap hπ P
  exact ⟨t,transportOfTop hπ P t w h⟩

theorem correctOnUnion {p : Z ⟶ A} {q : Z ⟶ B} {i : A ⟶ X} {j : B ⟶ X}
    [Mono i] [Mono j] (sq : IsPullback p q i j) {v : E ⟶ Y} (hv : Fibration v)
    {a : A ⟶ E} {b : B ⟶ E} {c : X ⟶ Y} {s : X ⟶ E}
    (hs : s ≫ v = c) (js : j ≫ s = b)
    (H : A ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = i ≫ s) (h₁ : ι₁ ≫ H = a)
    (hw : H ≫ v = fst _ _ ≫ i ≫ c) (hr : p ▷ Δ[1] ≫ H = fst _ _ ≫ p ≫ i ≫ s) :
    ∃ t : X ⟶ E, i ≫ t = a ∧ j ≫ t = b ∧ t ≫ v = c := by
  have ps : p ≫ i ≫ s = q ≫ b := by rw [← Category.assoc,sq.w,Category.assoc,js]
  have hb : b ≫ v = j ≫ c := by rw [← js,Category.assoc,hs]
  let U := IsPushout.of_hasPushout p q
  let l := pushout.inl p q
  let r := pushout.inr p q
  let m := U.desc i j sq.w
  have lm : l ≫ m = i := U.inl_desc _ _ _
  have rm : r ≫ m = j := U.inr_desc _ _ _
  have : Mono m := U.desc_mono_of_isPullback sq
  have V : IsPushout (p ▷ Δ[1]) (q ▷ Δ[1]) (l ▷ Δ[1]) (r ▷ Δ[1]) :=
    U.map (tensorRight Δ[1])
  have eq : p ▷ Δ[1] ≫ H = q ▷ Δ[1] ≫ fst _ _ ≫ b := by
    rw [hr,ps,whiskerRight_fst_assoc]
  let D := V.desc H (fst _ _ ≫ b) eq
  have lD : l ▷ Δ[1] ≫ D = H := V.inl_desc _ _ _
  have rD : r ▷ Δ[1] ≫ D = fst _ _ ≫ b := V.inr_desc _ _ _
  have hD : m ≫ s = ι₀ ≫ D := by
    apply U.hom_ext
    · change l ≫ _ = l ≫ _
      rw [← Category.assoc,lm,← Category.assoc l,← ι₀_comp,Category.assoc,lD,h₀]
    · change r ≫ _ = r ≫ _
      rw [← Category.assoc,rm,js,← Category.assoc,← ι₀_comp,Category.assoc,rD,
        ← Category.assoc,ι₀_fst,Category.id_comp]
  have d : D ≫ v = m ▷ Δ[1] ≫ fst _ _ ≫ c := by
    apply V.hom_ext
    · rw [← Category.assoc,lD,hw,whiskerRight_fst_assoc,whiskerRight_fst_assoc,
        ← Category.assoc l,lm]
    · rw [← Category.assoc,rD,Category.assoc,hb,whiskerRight_fst_assoc,
        whiskerRight_fst_assoc,← Category.assoc r,rm]
  obtain ⟨L,_,k,e⟩ := liftFromStart (i := m) hv s D (fst _ _ ≫ c) hD
    (by rw [hs,← Category.assoc,ι₀_fst,Category.id_comp]) d
  refine ⟨ι₁ ≫ L,?_,?_,?_⟩
  · rw [← lm,Category.assoc,← Category.assoc m,← ι₁_comp,Category.assoc,k,
      ← Category.assoc,← ι₁_comp,Category.assoc,lD,h₁]
  · rw [← rm,Category.assoc,← Category.assoc m,← ι₁_comp,Category.assoc,k,
      ← Category.assoc,← ι₁_comp,Category.assoc,rD,← Category.assoc,ι₁_fst,Category.id_comp]
  · rw [Category.assoc,e,← Category.assoc,ι₁_fst,Category.id_comp]

theorem liftOnUnion {p : Z ⟶ A} {q : Z ⟶ B} {i : A ⟶ X} {j : B ⟶ X}
    [Mono i] [Mono j] (sq : IsPullback p q i j)
    (hp : anodyneExtensions p) (hj : anodyneExtensions j)
    {v : E ⟶ Y} (hv : Fibration v)
    (a : A ⟶ E) (b : B ⟶ E) (c : X ⟶ Y)
    (w : p ≫ a = q ≫ b) (ha : a ≫ v = i ≫ c) (hb : b ≫ v = j ≫ c) :
    ∃ t : X ⟶ E, i ≫ t = a ∧ j ≫ t = b ∧ t ≫ v = c := by
  have := hj v ((HomotopicalAlgebra.fibration_iff v).mp hv)
  have h : CommSq b j v c := ⟨hb⟩
  let s := h.lift
  have hs : s ≫ v = c := h.fac_right
  have js : j ≫ s = b := h.fac_left
  have ps : p ≫ i ≫ s = q ≫ b := by rw [← Category.assoc,sq.w,Category.assoc,js]
  obtain ⟨H,h₀,h₁,hw,hr⟩ := relativeLift hp hv (s := i ≫ s)
    (by rw [Category.assoc,hs]) ha (ps.trans w.symm)
  exact correctOnUnion sq hv hs js H h₀ h₁ hw hr

private lemma monoCylinder (u : A ⟶ B) [Mono u] : Mono (u ▷ (Δ[1] : Base)) := by
  constructor
  intro T s t e
  apply CartesianMonoidalCategory.hom_ext
  · rw [← cancel_mono u,Category.assoc,Category.assoc,← whiskerRight_fst,
      ← Category.assoc,e,Category.assoc]
  · rw [← whiskerRight_snd u Δ[1],← Category.assoc,e,Category.assoc]

private lemma topSquare (u : A ⟶ B) [Mono u] :
    IsPullback ι₁ u (u ▷ Δ[1]) ι₁ := by
  have := monoCylinder u
  refine ⟨⟨ι₁_comp u⟩,⟨PullbackCone.isLimitAux' _ ?_⟩⟩
  intro s
  have h : (s.fst ≫ fst _ _) ≫ u = s.snd := by
    rw [Category.assoc,← whiskerRight_fst,← Category.assoc,s.condition,
      Category.assoc,ι₁_fst,Category.comp_id]
  refine ⟨s.fst ≫ fst _ _,?_,h,?_⟩
  · change (_ ≫ _) ≫ ι₁ = _
    rw [← cancel_mono (u ▷ Δ[1]),Category.assoc _ ι₁,ι₁_comp,← Category.assoc,h,s.condition]
  · intro m _ hm
    exact (cancel_mono u).mp (hm.trans h.symm)

theorem relativeTransport (hπ : Fibration π) (P : Track f g) (u : A ⟶ B) [Mono u]
    (a : Comp π (P.restrict u).map) (ha : Transport (P.restrict u) a) :
    ∃ t : Comp π P.map, Transport P t ∧ restrictComp t (u ▷ Δ[1]) = a := by
  let p := incl π ι₁ (P.restrict u).finish
  let q := incl π u (rfl : u ≫ g = u ≫ g)
  let i := incl π (u ▷ Δ[1]) (rfl : u ▷ Δ[1] ≫ P.map = (P.restrict u).map)
  let j := incl π ι₁ P.finish
  have hi : i ≫ pullback.fst P.map π = pullback.fst (P.restrict u).map π ≫ u ▷ Δ[1] :=
    pullback.lift_fst _ _ _
  have hq : q ≫ pullback.fst g π = pullback.fst (u ≫ g) π ≫ u := pullback.lift_fst _ _ _
  have w : p ≫ i = q ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc,hi,Category.assoc]
      unfold p j
      rw [incl,pullback.lift_fst_assoc,incl,pullback.lift_fst,← Category.assoc q,
        hq,Category.assoc,Category.assoc,ι₁_comp]
    · simp [p,q,i,j,incl,Track.restrict]
  have sq : IsPullback p q i j := by
    apply IsPullback.of_bot _ w (inclPullback ι₁ P.finish).flip
    rw [hq,hi]
    exact (inclPullback ι₁ (P.restrict u).finish).flip.paste_vert (topSquare u)
  have := monoCylinder u
  have : Mono (ι₁ : B ⟶ B ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst B)
  have : Mono i := (inclPullback (π := π) (f := P.map) (u ▷ Δ[1]) rfl).mono_snd_of_mono
  have : Mono j := (inclPullback (π := π) ι₁ P.finish).mono_snd_of_mono
  obtain ⟨t,ht,hj,hw⟩ := liftOnUnion sq (topAnodyne hπ (P.restrict u)) (topAnodyne hπ P)
    hπ a (pullback.snd g π) (pullback.fst P.map π ≫ fst _ _ ≫ g)
    (ha.2.trans (pullback.lift_snd _ _ _).symm)
    (by rw [ha.1.choose,← Category.assoc i,hi,Category.assoc,whiskerRight_fst_assoc])
    (by unfold j; rw [incl,pullback.lift_fst_assoc,Category.assoc,← Category.assoc ι₁,
          ι₁_fst,Category.id_comp,pullback.condition])
  exact ⟨t,transportOfTop hπ P t hw hj,ht⟩

theorem transports : Transports := by
  intro r E π h B f g P
  exact ⟨existsTransport h.1 P,fun _ => comparisonBottom P,
    transportsUnique h.1 P,fun _ u _ => relativeTransport h.1 P u⟩

theorem liftFromFinish {i : A ⟶ X} [Mono i] {p : E ⟶ Y} (hp : Fibration p)
    (s : X ⟶ E) (b : A ⊗ Δ[1] ⟶ E) (c : X ⊗ Δ[1] ⟶ Y)
    (h : i ≫ s = ι₁ ≫ b) (hs : s ≫ p = ι₁ ≫ c) (hb : b ≫ p = i ▷ Δ[1] ≫ c) :
    ∃ d : X ⊗ Δ[1] ⟶ E, ι₁ ≫ d = s ∧ i ▷ Δ[1] ≫ d = b ∧ d ≫ p = c := by
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) i (vertex 1)
  have hl := anodyneExtensions_pushoutObjObjι q (vertex_anodyne 1) p
    ((HomotopicalAlgebra.fibration_iff p).mp hp)
  obtain ⟨d,e,k,l⟩ := prismLift q hl (fst _ _ ≫ s) b c
    (by rw [whiskerRight_fst_assoc,h]; rfl)
    (by rw [Category.assoc,hs]; rfl) hb
  exact ⟨d,congrArg (atZero ≫ ·) e,k,l⟩

private lemma bottomCylinder (X : Base) : anodyneExtensions (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  intro E Y p hp
  have := (vertex_anodyne 0).whiskerLeft X p hp
  constructor
  intro a c sq
  have sq' : CommSq (fst _ _ ≫ a) (X ◁ vertex 0) p c :=
    ⟨by rw [Category.assoc,sq.w]; rfl⟩
  exact ⟨⟨sq'.lift,congrArg (atZero ≫ ·) sq'.fac_left,sq'.fac_right⟩⟩

section Homotopies
variable {p : X ⟶ B} {q : Y ⟶ B} {a b c : X ⟶ Y}

private lemma reverseOver (hq : Fibration q) (H : OverHomotopy p q a b) :
    OverHomotopy p q b a := by
  obtain ⟨h,h₀,h₁,w⟩ := H
  have ha : a ≫ q = p := by rw [← h₀,Category.assoc,w,← Category.assoc,ι₀_fst,Category.id_comp]
  obtain ⟨k,k₀,k₁,e,_⟩ := relativeLift (bottomCylinder X) hq w
    (t := fst _ _ ≫ a) (by rw [Category.assoc,ha])
    (by rw [h₀,← Category.assoc,ι₀_fst,Category.id_comp])
  refine ⟨(ι₁ : X ⟶ _) ▷ Δ[1] ≫ k,?_,?_,?_⟩
  · rw [← Category.assoc,ι₀_comp,Category.assoc,k₀,h₁]
  · rw [← Category.assoc,ι₁_comp,Category.assoc,k₁,← Category.assoc,ι₁_fst,Category.id_comp]
  · rw [Category.assoc,e,whiskerRight_fst_assoc,← Category.assoc ι₁,ι₁_fst,Category.id_comp]

private def diagonal (X : Base) : X ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (snd _ _)

private lemma transOver (hq : Fibration q) (H : OverHomotopy p q a b)
    (K : OverHomotopy p q b c) : OverHomotopy p q a c := by
  obtain ⟨h,h₀,h₁,w⟩ := H
  obtain ⟨k,k₀,k₁,e⟩ := K
  have : Mono (ι₁ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst X)
  obtain ⟨L,l₀,l₁,l⟩ := liftFromStart (i := ι₁) hq h k (fst _ _ ≫ fst _ _ ≫ p)
    (h₁.trans k₀.symm) (by rw [w,← Category.assoc,ι₀_fst,Category.id_comp])
    (by rw [e,whiskerRight_fst_assoc,← Category.assoc ι₁,ι₁_fst,Category.id_comp])
  refine ⟨diagonal X ≫ L,?_,?_,?_⟩
  · have e₀ : ι₀ ≫ diagonal X = ι₀ ≫ ι₀ := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    rw [← Category.assoc,e₀,Category.assoc,l₀,h₀]
  · have e₁ : ι₁ ≫ diagonal X = ι₁ ≫ (ι₁ : X ⟶ _) ▷ Δ[1] := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    rw [← Category.assoc,e₁,Category.assoc,l₁,k₁]
  · rw [Category.assoc,l,← Category.assoc,diagonal,lift_fst,Category.id_comp]

private lemma preOver {T : Base} (H : OverHomotopy p q a b) (s : T ⟶ X) :
    OverHomotopy (s ≫ p) q (s ≫ a) (s ≫ b) := by
  obtain ⟨h,h₀,h₁,w⟩ := H
  exact ⟨s ▷ Δ[1] ≫ h,by rw [← Category.assoc,ι₀_comp,Category.assoc,h₀],
    by rw [← Category.assoc,ι₁_comp,Category.assoc,h₁],
    by rw [Category.assoc,w,whiskerRight_fst_assoc]⟩
end Homotopies


section Fibres
variable {v : Z ⟶ Y} {q : Y ⟶ B} {a : Δ[0] ⟶ B}

private lemma verticalize (hv : Fibration v) (s : pullback a q ⟶ Z)
    (hs : s ≫ v = pullback.snd a q) (y : A ⟶ pullback a q)
    (z : A ⟶ Z) (w : z ≫ v = y ≫ pullback.snd a q)
    (H : OverHomotopy (y ≫ pullback.fst a q ≫ a) (v ≫ q) (y ≫ s) z) :
    OverHomotopy (z ≫ v) v (y ≫ s) z := by
  obtain ⟨h,h₀,h₁,e⟩ := H
  let L := pullback.lift (f := a) (g := q) (fst _ _ ≫ y ≫ pullback.fst a q)
    (h ≫ v) (by simp only [Category.assoc,e])
  have l₀ : ι₀ ≫ L = y := by
    apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · rw [Category.assoc, show L ≫ pullback.snd a q = _ from pullback.lift_snd _ _ _,
        ← Category.assoc,h₀,Category.assoc,hs]
  have l₁ : ι₁ ≫ L = y := by
    apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · rw [Category.assoc, show L ≫ pullback.snd a q = _ from pullback.lift_snd _ _ _,
        ← Category.assoc,h₁,w]
  obtain ⟨K,k₀,k₁,k,_⟩ := relativeLift (bottomCylinder A) hv
    (s := L ≫ s) (t := h) (b := h ≫ v)
    (by rw [Category.assoc,hs]; exact pullback.lift_snd _ _ _) rfl
    (by rw [← Category.assoc,l₀,h₀])
  refine ⟨(ι₁ : A ⟶ _) ▷ Δ[1] ≫ K,?_,?_,?_⟩
  · rw [← Category.assoc,ι₀_comp,Category.assoc,k₀,← Category.assoc,l₁]
  · rw [← Category.assoc,ι₁_comp,Category.assoc,k₁,h₁]
  · rw [Category.assoc,k,whiskerRight_fst_assoc,← Category.assoc ι₁,h₁]


private lemma fibreLiftOfSection (hv : Fibration v) (s : pullback a q ⟶ Z)
    (hs : s ≫ v = pullback.snd a q)
    (H : ∀ (y : A ⟶ pullback a q) (z : A ⟶ Z), z ≫ v = y ≫ pullback.snd a q →
      OverHomotopy (y ≫ pullback.fst a q ≫ a) (v ≫ q) (y ≫ s) z)
    (j : A ⟶ X) [Mono j] (z : A ⟶ Z) (b : X ⟶ Y) (w : z ≫ v = j ≫ b)
    (f : X ⟶ Δ[0]) (hb : f ≫ a = b ≫ q) :
    ∃ l : X ⟶ Z, j ≫ l = z ∧ l ≫ v = b := by
  let y := pullback.lift f b hb
  have yz : z ≫ v = (j ≫ y) ≫ pullback.snd a q := by simp [w,y]
  obtain ⟨K,k₀,k₁,k⟩ := verticalize hv s hs (j ≫ y) z yz (H _ _ yz)
  obtain ⟨L,_,h,e⟩ := liftFromStart (i := j) hv (y ≫ s) K (fst _ _ ≫ b)
    (by rw [k₀,Category.assoc])
    (by rw [Category.assoc,hs,← Category.assoc ι₀,ι₀_fst,Category.id_comp]; exact pullback.lift_snd _ _ _)
    (by rw [k,w,whiskerRight_fst_assoc])
  exact ⟨ι₁ ≫ L,by rw [← Category.assoc,← ι₁_comp,Category.assoc,h,k₁],
    by rw [Category.assoc,e,← Category.assoc,ι₁_fst,Category.id_comp]⟩


private def lastVertex (n : ℕ) : (Δ[0] : Base) ⟶ Δ[n] where
  app i := ↾fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (Fin.last n))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private def toLast (n : ℕ) : (Δ[n] : Base) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun x => stdSimplex.objMk
    ⟨fun k => if stdSimplex.asOrderHom x.2 k = 0 then stdSimplex.asOrderHom x.1 k else Fin.last n,
      by
        intro i j hij
        have h := (stdSimplex.asOrderHom x.2).monotone hij
        dsimp only
        split <;> split
        · exact (stdSimplex.asOrderHom x.1).monotone hij
        · exact Fin.le_last _
        · rename_i hn he
          exact (hn (le_antisymm (h.trans he.le) (Fin.zero_le _))).elim
        · exact le_rfl⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private lemma toLast_start (n : ℕ) : ι₀ ≫ toLast n = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨⟨m⟩⟩ := m
  apply SSet.stdSimplex.ext
  intro k
  change (if (0 : Fin 2) = 0 then x k else Fin.last n) = x k
  simp

private lemma toLast_finish (n : ℕ) :
    ι₁ ≫ toLast n = stdSimplex.isTerminalObj₀.from _ ≫ lastVertex n := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem boundaryOfFibre (hv : Fibration v) (q : Y ⟶ B)
    (h : ∀ (A X : Base) (j : A ⟶ X) [Mono j] (z : A ⟶ Z) (b : X ⟶ Y),
      z ≫ v = j ≫ b → ∀ (f : X ⟶ Δ[0]) (a : Δ[0] ⟶ B), f ≫ a = b ≫ q →
        ∃ l : X ⟶ Z, j ≫ l = z ∧ l ≫ v = b) : I.rlp v := by
  rintro _ _ _ ⟨n⟩
  constructor
  intro z b sq
  let j := (∂Δ[n] : (Δ[n] : Base).Subcomplex).ι
  have := bottomCylinder (∂Δ[n] : Base) v ((HomotopicalAlgebra.fibration_iff v).mp hv)
  have sq' : CommSq z ι₀ v (j ▷ Δ[1] ≫ toLast n ≫ b) :=
    ⟨by rw [← Category.assoc ι₀,ι₀_comp,Category.assoc,← Category.assoc ι₀,
      toLast_start,Category.id_comp]; exact sq.w⟩
  let H := sq'.lift
  have e : H ≫ v = j ▷ Δ[1] ≫ toLast n ≫ b := sq'.fac_right
  have w : (ι₁ ≫ H) ≫ v = j ≫ ι₁ ≫ toLast n ≫ b := by
    rw [Category.assoc,e,← Category.assoc ι₁,ι₁_comp,Category.assoc]
  obtain ⟨l,hl,k⟩ := h _ _ j _ _ w (stdSimplex.isTerminalObj₀.from _)
    (lastVertex n ≫ b ≫ q) (by rw [← Category.assoc ι₁,toLast_finish]; simp)
  obtain ⟨K,h₁,s,t⟩ := liftFromFinish (i := j) hv l H (toLast n ≫ b) hl k e
  refine ⟨⟨ι₀ ≫ K,?_,?_⟩⟩
  · change j ≫ _ = _
    rw [← Category.assoc,← ι₀_comp,Category.assoc,s]
    exact sq'.fac_left
  · rw [Category.assoc,t,← Category.assoc,toLast_start,Category.id_comp]


private lemma actOnFibre {T : Base} {p : X ⟶ B} {l m : T ⟶ pullback a q}
    (d : pullback a q ⟶ X) (hd : d ≫ p = pullback.fst a q ≫ a)
    (b : T ⟶ B) (hb : b = l ≫ pullback.fst a q ≫ a)
    (H : OverHomotopy b q (l ≫ pullback.snd a q) (m ≫ pullback.snd a q)) :
    OverHomotopy b p (l ≫ d) (m ≫ d) := by
  obtain ⟨h,h₀,h₁,w⟩ := H
  let L := pullback.lift (f := a) (g := q) (fst _ _ ≫ l ≫ pullback.fst a q)
    h (by rw [w,hb,Category.assoc,Category.assoc])
  have L₀ : ι₀ ≫ L = l := by
    apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · simp [L,h₀]
  have L₁ : ι₁ ≫ L = m := by
    apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · simp [L,h₁]
  refine ⟨L ≫ d,by rw [← Category.assoc,L₀],by rw [← Category.assoc,L₁],?_⟩
  rw [Category.assoc,hd,hb]
  simp [L]

private lemma fromFibreHomotopy {p : X ⟶ B} {l m : X ⟶ pullback a q}
    (h : SSet.Homotopy l m) (hp : p = l ≫ pullback.fst a q ≫ a) :
    OverHomotopy p q (l ≫ pullback.snd a q) (m ≫ pullback.snd a q) := by
  refine ⟨h.h ≫ pullback.snd a q,h.h₀_assoc _,h.h₁_assoc _,?_⟩
  rw [Category.assoc,← pullback.condition,hp,← Category.assoc,← Category.assoc l,
      ← Category.assoc]
  exact congrArg (· ≫ a) stdSimplex.ext₀


private lemma inverseOnVertex {p : X ⟶ B} {e : X ⟶ Y} (hv : Fibration v) (hq : Fibration q)
    (i : X ⟶ Z) (hi : i ≫ v = e) (he : e ≫ q = p)
    (l : pullback a p ⟶ pullback a q)
    (hl : l ≫ pullback.snd a q = pullback.snd a p ≫ e)
    (equiv : Extension.Equivalence l) :
    ∃ s : pullback a q ⟶ Z, s ≫ v = pullback.snd a q ∧
      OverHomotopy (pullback.fst a p ≫ a) (v ≫ q) (l ≫ s) (pullback.snd a p ≫ i) := by
  obtain ⟨d,⟨h⟩,⟨k⟩⟩ := equiv
  have H := fromFibreHomotopy (p := pullback.fst a q ≫ a) k
    (by rw [← Category.assoc]; exact congrArg (· ≫ a) stdSimplex.ext₀)
  obtain ⟨K,h₀,h₁,w⟩ := H
  rw [Category.assoc,hl] at h₀
  rw [Category.id_comp] at h₁
  have := bottomCylinder (pullback a q) v ((HomotopicalAlgebra.fibration_iff v).mp hv)
  have sq : CommSq (d ≫ pullback.snd a p ≫ i) ι₀ v K :=
    ⟨by rw [Category.assoc,Category.assoc,hi,h₀]⟩
  let D := sq.lift
  have D₀ : ι₀ ≫ D = d ≫ pullback.snd a p ≫ i := sq.fac_left
  have Dv : D ≫ v = K := sq.fac_right
  have hz : Fibration (v ≫ q) := by infer_instance
  refine ⟨ι₁ ≫ D,by rw [Category.assoc,Dv,h₁],?_⟩
  have L : OverHomotopy (pullback.fst a p ≫ a) (v ≫ q)
      (l ≫ d ≫ pullback.snd a p ≫ i) (l ≫ ι₁ ≫ D) := by
    refine ⟨l ▷ Δ[1] ≫ D,by rw [← Category.assoc,ι₀_comp,Category.assoc,D₀],
      by rw [← Category.assoc,ι₁_comp,Category.assoc],?_⟩
    rw [Category.assoc,← Category.assoc D,Dv,w,whiskerRight_fst_assoc,
      ← Category.assoc l,show l ≫ pullback.fst a q = pullback.fst a p from stdSimplex.ext₀]
  apply transOver hz (reverseOver hz L)
  refine ⟨h.h ≫ pullback.snd a p ≫ i,?_,?_,?_⟩
  · rw [h.h₀_assoc,Category.assoc]
  · rw [h.h₁_assoc,Category.id_comp]
  · rw [Category.assoc,Category.assoc,← Category.assoc i,hi,he,← pullback.condition,
        ← Category.assoc,← Category.assoc (fst _ _)]
    exact congrArg (· ≫ a) stdSimplex.ext₀


theorem boundaryOfFactor {p : X ⟶ B} {e : X ⟶ Y} (hv : Fibration v)
    (hq : Fibration q) (i : X ⟶ Z) (k : Z ⟶ X) (hi : i ≫ v = e)
    (hk : k ≫ p = v ≫ q) (D : OverHomotopy (v ≫ q) (v ≫ q) (k ≫ i) (𝟙 Z))
    (he : Fibrewise (𝟙 B) p q e) : I.rlp v := by
  obtain ⟨w,H⟩ := he
  simp only [Category.comp_id] at w H
  have hz : Fibration (v ≫ q) := by infer_instance
  apply boundaryOfFibre hv q
  intro A T j mj z b u f a hb
  let l := pullback.lift (f := a) (g := q) (pullback.fst a p)
    (pullback.snd a p ≫ e) (by rw [Category.assoc,w,pullback.condition])
  have hl := H a
  obtain ⟨s,hs,L⟩ := inverseOnVertex hv hq i hi w l (pullback.lift_snd _ _ _) hl
  refine fibreLiftOfSection hv s hs ?_ j z b u f hb
  intro y z e'
  have h : z ≫ v ≫ q = y ≫ pullback.fst a q ≫ a := by
    rw [← Category.assoc,e',Category.assoc,pullback.condition]
  let x := pullback.lift (f := a) (g := p) (y ≫ pullback.fst a q)
    (z ≫ k) (by rw [Category.assoc,Category.assoc,hk,h])
  have Dx := preOver D z
  rw [h,Category.comp_id] at Dx
  have Lx := preOver L x
  change OverHomotopy (x ≫ pullback.fst a p ≫ a) (v ≫ q) (x ≫ l ≫ s)
    (x ≫ pullback.snd a p ≫ i) at Lx
  rw [← Category.assoc x,show x ≫ pullback.fst a p = _ from pullback.lift_fst _ _ _,
    Category.assoc,← Category.assoc x l,← Category.assoc x (pullback.snd a p),
    show x ≫ pullback.snd a p = _ from pullback.lift_snd _ _ _,Category.assoc z] at Lx
  have Ly : OverHomotopy (y ≫ pullback.fst a q ≫ a) q
      ((x ≫ l) ≫ pullback.snd a q) (y ≫ pullback.snd a q) := by
    obtain ⟨d,d₀,d₁,dw⟩ := Dx
    refine ⟨d ≫ v,?_,?_,by rw [Category.assoc,dw]⟩
    · rw [← Category.assoc,d₀,Category.assoc,Category.assoc,hi]
      simp [l,x]
    · rw [← Category.assoc,d₁,e']
  have E := actOnFibre (p := v ≫ q) s (by rw [← Category.assoc,hs,pullback.condition])
    _ (by rw [← Category.assoc,← Category.assoc]; exact congrArg (· ≫ a) stdSimplex.ext₀) Ly
  exact transOver hz (reverseOver hz E) (transOver hz Lx Dx)
end Fibres


theorem inverse : Inverse := by
  intro B X Y p q e hp hq he
  obtain ⟨Z,i,v,hiv,hi,hv⟩ := MorphismProperty.factorizationData J.rlp.llp J.rlp e
  change anodyneExtensions i at hi
  have hv' : Fibration v := (SSet.modelCategoryQuillen.fibration_iff v).mpr hv
  have hz : Fibration (v ≫ q) := by infer_instance
  have w : e ≫ q = p := he.choose.trans (Category.comp_id _)
  have := hi p ((HomotopicalAlgebra.fibration_iff p).mp hp)
  have sq : CommSq (𝟙 X) i p (v ≫ q) := ⟨by rw [Category.id_comp,← Category.assoc,hiv,w]⟩
  let k := sq.lift
  have ik : i ≫ k = 𝟙 X := sq.fac_left
  have hk : k ≫ p = v ≫ q := sq.fac_right
  obtain ⟨D,h₀,h₁,h,_⟩ := relativeLift hi hz (s := k ≫ i) (t := 𝟙 Z) (b := v ≫ q)
    (by rw [Category.assoc,← Category.assoc i,hiv,w,hk]) (Category.id_comp _)
    (by rw [← Category.assoc,ik,Category.id_comp,Category.comp_id])
  have hvb := boundaryOfFactor hv' hq i k hiv hk ⟨D,h₀,h₁,h⟩ he
  refine inverseOfFactorization p q e i k v ik hiv hk ?_ hvb
  exact ⟨D ≫ v,by rw [← Category.assoc,h₀,Category.assoc,hiv],
    by rw [← Category.assoc,h₁,Category.id_comp],by rw [Category.assoc,h]⟩


namespace ExtensionObject

variable (u : A ⟶ B) (p : X ⟶ A) (q : Y ⟶ B) (e : X ⟶ Y)

/-- Simplices of the extension. The section is given on exactly the
part of the parameter simplex mapping into the subobject. -/
structure Cell (i : C) where
  y : Y.obj i
  val : ∀ {j : C} (g : i ⟶ j) (a : A.obj j),
    u.app j a = B.map g (q.app i y) → X.obj j
  base : ∀ {j} g a h, p.app j (val g a h) = a
  cmp : ∀ {j} g a h, e.app j (val g a h) = Y.map g y
  nat : ∀ {j k} (g : i ⟶ j) a h (l : j ⟶ k) h',
    val (g ≫ l) (A.map l a) h' = X.map l (val g a h)

variable {u p q e}

private lemma cellExt {i : C} {s t : Cell u p q e i} (h : s.y = t.y)
    (k : ∀ {j} (g : i ⟶ j) a hs ht, s.val g a hs = t.val g a ht) : s = t := by
  rcases s with ⟨y,v,_,_,_⟩
  rcases t with ⟨z,w,_,_,_⟩
  change y = z at h
  subst z
  have hv : @v = @w := by
    funext j g a h
    exact k g a h h
  subst w
  rfl

def Cell.restrict {i j : C} (s : Cell u p q e i) (g : i ⟶ j) : Cell u p q e j where
  y := Y.map g s.y
  val l a h := s.val (g ≫ l) a (by simpa [NatTrans.naturality_apply] using h)
  base _ _ _ := s.base _ _ _
  cmp _ _ _ := by rw [s.cmp]; simp
  nat l a h k h' := by
    dsimp
    simpa only [Category.assoc] using s.nat (g ≫ l) a
      (by simpa [NatTrans.naturality_apply] using h) k
      (by simpa [NatTrans.naturality_apply] using h')

variable (u p q e)

def total : Base where
  obj := Cell u p q e
  map g := ↾fun s => s.restrict g
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro s
    apply cellExt
    · exact ConcreteCategory.congr_hom (Y.map_id i) s.y
    · intro j g a h k
      change s.val (𝟙 i ≫ g) a _ = s.val g a _
      simp
  map_comp {i j k} g l := by
    apply ConcreteCategory.hom_ext
    intro s
    apply cellExt
    · exact ConcreteCategory.congr_hom (Y.map_comp g l) s.y
    · intro n h a w v
      change s.val ((g ≫ l) ≫ h) a _ = s.val (g ≫ l ≫ h) a _
      simp

def proj : total u p q e ⟶ Y where
  app _ := ↾fun s => s.y
  naturality _ _ _ := rfl

abbrev base := proj u p q e ≫ q

variable {u p q e} [Mono u]

private lemma inj (i : C) : Function.Injective (u.app i) :=
  (CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (u.app i))

def includeX (w : e ≫ q = p ≫ u) : X ⟶ total u p q e where
  app i := ↾fun x => {
    y := e.app i x
    val := fun g _ _ => X.map g x
    base := by
      intro j g a h
      apply inj (u := u)
      have W : q.app i (e.app i x) = u.app i (p.app i x) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app w i) x
      rw [h,W,NatTrans.naturality_apply,NatTrans.naturality_apply]
    cmp := fun g _ _ => e.naturality_apply g x
    nat := fun g _ _ l _ => ConcreteCategory.congr_hom (X.map_comp g l) x }
  naturality i j g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply cellExt
    · exact e.naturality_apply g x
    · intro k l a h t
      exact (ConcreteCategory.congr_hom (X.map_comp g l) x).symm


omit [Mono u] in
private lemma valEq {i j : C} {s t : Cell u p q e i} (w : s = t)
    (g : i ⟶ j) a h k : s.val g a h = t.val g a k := by subst t; rfl

theorem cartesian (w : e ≫ q = p ≫ u) :
    IsPullback p (includeX w) u (base u p q e) := by
  apply IsPullback.of_forall_isPullback_app
  intro i
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app w.symm i,?_,?_⟩
  · rintro x y ⟨hp,h⟩
    have he : q.app i (e.app i x) = u.app i (p.app i x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app w i) x
    have he' : q.app i (e.app i y) = u.app i (p.app i x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app w i) y).trans (congrArg (u.app i) hp.symm)
    have H := valEq (s := (includeX w).app i x) (t := (includeX w).app i y) h
      (𝟙 i) (p.app i x) (by change _ = B.map _ (q.app i (e.app i x)); simp [he])
      (by change _ = B.map _ (q.app i (e.app i y)); simp [he'])
    change X.map (𝟙 i) x = X.map (𝟙 i) y at H
    simpa using H
  · intro a s h
    change u.app i a = q.app i s.y at h
    have hi : u.app i a = B.map (𝟙 i) (q.app i s.y) := by simpa
    refine ⟨s.val (𝟙 i) a hi,s.base _ _ _,?_⟩
    apply cellExt
    · change e.app i (s.val (𝟙 i) a hi) = s.y
      simpa using s.cmp (𝟙 i) a hi
    · intro j g b _ hb
      have ha : b = A.map g a := inj (u := u) j (by rw [hb,NatTrans.naturality_apply,h])
      subst b
      change X.map g (s.val (𝟙 i) a hi) = s.val g (A.map g a) hb
      simpa using (s.nat (𝟙 i) a hi g (by simpa using hb)).symm

theorem small (u : A ⟶ B) [Mono u] (e : X ⟶ Y) (hp : SmallLifts p) (hq : SmallLifts q) :
    SmallLifts (base u p q e) := by
  intro i b
  let F (j : C) (g : i ⟶ j) := {a // u.app j a = B.map g b}
  have sub (j : C) (g : i ⟶ j) : Subsingleton (F j g) :=
    ⟨fun a c => Subtype.ext (inj (u := u) j (a.property.trans c.property.symm))⟩
  let V := ∀ j (g : i ⟶ j) (a : F j g), {x // p.app j x = a.val}
  have sm : Small.{0} V := by
    unfold V
    have hp' : ∀ j a, Small.{0} {x // p.app j x = a} := hp
    infer_instance
  have sy := hq i b
  let code : {s // (base u p q e).app i s = b} → {y // q.app i y = b} × V :=
    fun s => (⟨s.val.y,s.property⟩,fun j g a =>
      ⟨s.val.val g a.val (a.property.trans (congrArg (B.map g) s.property.symm)),s.val.base _ _ _⟩)
  apply small_of_injective (f := code)
  intro s t h
  apply Subtype.ext
  apply cellExt
  · exact congrArg (fun x => x.1.val) h
  · intro j g a hs ht
    let a' : F j g := ⟨a,hs.trans (congrArg (B.map g) s.property)⟩
    exact congrArg (fun x => (x.2 j g a').val) h


variable {T P : Base} {r : P ⟶ T} {f : P ⟶ A} {b : T ⟶ B}

omit [Mono u] in
private lemma recover {s t : Cell u p q e i} {j : C} (g : i ⟶ j)
    (w : s.restrict g = t.restrict g) (a : A.obj j) h k : s.val g a h = t.val g a k := by
  have e' := valEq w (𝟙 j) a (by simpa [Cell.restrict,NatTrans.naturality_apply] using h)
    (by simpa [Cell.restrict,NatTrans.naturality_apply] using k)
  simpa [Cell.restrict] using e'

omit [Mono u] in
theorem unique (sq : IsPullback r f b u) {s t : T ⟶ total u p q e}
    (hs : s ≫ base u p q e = b) (v : s ≫ proj u p q e = t ≫ proj u p q e)
    (w : r ≫ s = r ≫ t) : s = t := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  apply cellExt
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app v i) x
  · intro j g a h k
    have hx : b.app j (T.map g x) = u.app j a := by
      rw [NatTrans.naturality_apply,← hs]
      exact h.symm
    obtain ⟨z,hz,_⟩ := ((Types.isPullback_iff _ _ _ _).mp (sq.app j)).2.2 _ _ hx
    apply recover g _ a h k
    change (total u p q e).map g (s.app i x) = (total u p q e).map g (t.app i x)
    rw [← s.naturality_apply,← t.naturality_apply,← hz]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w j) z

theorem glue (w : e ≫ q = p ≫ u) (sq : IsPullback r f b u)
    (c : T ⟶ Y) (d : P ⟶ X) (hc : c ≫ q = b) (hd : d ≫ p = f)
    (h : d ≫ e = r ≫ c) :
    ∃ l : T ⟶ total u p q e, l ≫ proj u p q e = c ∧ r ≫ l = d ≫ includeX w := by
  choose pick hp hf using fun i => ((Types.isPullback_iff _ _ _ _).mp (sq.app i)).2.2
  have : Mono r := sq.mono_fst_of_mono
  have eq {i j : C} (g : i ⟶ j) (x : T.obj i) (a : A.obj j)
      (h : u.app j a = B.map g (q.app i (c.app i x))) : b.app j (T.map g x) = u.app j a := by
    rw [NatTrans.naturality_apply,← hc,h]
    rfl
  let L : T ⟶ total u p q e := {
    app := fun i => ↾fun x => {
      y := c.app i x
      val := fun {j} g a h => d.app j (pick j (T.map g x) a (eq g x a h))
      base := by
        intro j g a k
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hd j) _).trans (hf _ _ _ _)
      cmp := by
        intro j g a k
        rw [← c.naturality_apply]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app h j) _).trans ?_
        exact congrArg (c.app j) (hp _ _ _ _)
      nat := by
        intro j k g a l m n
        rw [← d.naturality_apply]
        apply congrArg (d.app k)
        apply inj (u := r)
        rw [hp,NatTrans.naturality_apply,hp]
        simp }
    naturality := by
      intro i j g
      apply ConcreteCategory.hom_ext
      intro x
      apply cellExt
      · exact c.naturality_apply g x
      · intro k l a h k'
        apply congrArg (d.app k)
        apply inj (u := r)
        rw [hp,hp]
        simp
        rfl }
  refine ⟨L,rfl,?_⟩
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  apply cellExt
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h.symm i) x
  · intro j g a l k
    change d.app j (pick j (T.map g (r.app i x)) a _) = X.map g (d.app i x)
    rw [← d.naturality_apply]
    apply congrArg (d.app j)
    apply inj (u := r)
    rw [hp,NatTrans.naturality_apply]


private lemma equivPost {e : X ⟶ Y} (h : Extension.Equivalence e) (i : Y ≅ Z) :
    Extension.Equivalence (e ≫ i.hom) := by
  obtain ⟨d,⟨H⟩,⟨K⟩⟩ := h
  refine ⟨i.inv ≫ d, ?_, ⟨?_⟩⟩
  · simpa using (show Nonempty (SSet.Homotopy (e ≫ d) (𝟙 X)) from ⟨H⟩)
  · refine ⟨i.inv ▷ Δ[1] ≫ K.h ≫ i.hom, ?_, ?_, ?_⟩
    · change _ = (i.inv ≫ d) ≫ e ≫ i.hom
      rw [← Category.assoc, ι₀_comp, Category.assoc, K.h₀_assoc, Category.assoc, Category.assoc]
    · change _ = 𝟙 Z
      rw [← Category.assoc, ι₁_comp, Category.assoc, K.h₁_assoc, Category.id_comp, Iso.inv_hom_id]
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro z
      exact False.elim z.1.property

theorem fibrewisePull (he : Fibrewise u p q e) :
    Fibrewise (𝟙 A) p (pullback.fst u q) (pullback.lift p e he.choose.symm) := by
  refine ⟨by rw [pullback.lift_fst,Category.comp_id],fun a => ?_⟩
  have h := equivPost (he.choose_spec a) (pullbackRightPullbackFstIso u q a).symm
  apply (show ∀ {l m : pullback a p ⟶ pullback a (pullback.fst u q)},
      Extension.Equivalence l → m = l → Extension.Equivalence m from
      fun h e => e.symm ▸ h) h
  apply pullback.hom_ext
  · erw [pullback.lift_fst,Category.assoc]
    exact stdSimplex.ext₀
  · erw [pullback.lift_snd,Category.assoc]
    apply pullback.hom_ext
    · simp
      erw [pullbackRightPullbackFstIso_inv_snd_fst u q a,pullback.lift_fst_assoc,pullback.condition]
    · simp
      erw [pullbackRightPullbackFstIso_inv_snd_snd u q a,pullback.lift_snd]

theorem flexibleLift (hp : Fibration p) (hq : Fibration q) (he : Fibrewise u p q e)
    (j : T ⟶ P) [Mono j] (x : T ⟶ X) (y : P ⟶ Y) (a : P ⟶ A)
    (h : x ≫ e = j ≫ y) (hx : x ≫ p = j ≫ a) (hy : a ≫ u = y ≫ q) :
    ∃ (d : P ⟶ X) (H : P ⊗ Δ[1] ⟶ Y), j ≫ d = x ∧ d ≫ p = a ∧ ι₀ ≫ H = y ∧
      ι₁ ≫ H = d ≫ e ∧ H ≫ q = fst _ _ ≫ y ≫ q ∧ j ▷ Δ[1] ≫ H = fst _ _ ≫ j ≫ y := by
  let m := pullback.lift p e he.choose.symm
  let n := pullback.lift a y hy
  have xm : x ≫ m = j ≫ n := by
    apply pullback.hom_ext <;> simp [m,n,hx,h]
  obtain ⟨W,i,v,iv,hi,hv⟩ := MorphismProperty.factorizationData J.rlp.llp J.rlp m
  change anodyneExtensions i at hi
  have hv' : Fibration v := (SSet.modelCategoryQuillen.fibration_iff v).mpr hv
  let q' := pullback.fst u q
  have hq' : Fibration q' := pullbackFibration hq u
  have hz : Fibration (v ≫ q') := by infer_instance
  have := hi p ((HomotopicalAlgebra.fibration_iff p).mp hp)
  have sq : CommSq (𝟙 X) i p (v ≫ q') := ⟨by
    rw [Category.id_comp,← Category.assoc,iv]; exact (pullback.lift_fst _ _ _).symm⟩
  let k := sq.lift
  have ik : i ≫ k = 𝟙 X := sq.fac_left
  have hk : k ≫ p = v ≫ q' := sq.fac_right
  obtain ⟨D,d₀,d₁,dw,_⟩ := relativeLift hi hz (s := k ≫ i) (t := 𝟙 W) (b := v ≫ q')
    (by rw [Category.assoc,← Category.assoc i,iv]; simp [m,q',hk])
    (Category.id_comp _) (by rw [← Category.assoc,ik,Category.id_comp,Category.comp_id])
  have trivial := boundaryOfFactor hv' hq' i k iv hk ⟨D,d₀,d₁,dw⟩ (fibrewisePull he)
  rw [← rlp_monomorphisms] at trivial
  have := trivial j (by exact inferInstanceAs (Mono j))
  have sq' : CommSq (x ≫ i) j v n := ⟨by rw [Category.assoc,iv,xm]⟩
  let t := sq'.lift
  have jt : j ≫ t = x ≫ i := sq'.fac_left
  have tv : t ≫ v = n := sq'.fac_right
  obtain ⟨K,h₀,h₁,w,r⟩ := relativeLift hi hz (s := 𝟙 W) (t := k ≫ i) (b := v ≫ q')
    (Category.id_comp _) (by rw [Category.assoc,← Category.assoc i,iv]; simp [m,q',hk])
    (by rw [← Category.assoc,ik,Category.id_comp,Category.comp_id])
  have ie : i ≫ v ≫ pullback.snd u q = e := by rw [← Category.assoc,iv]; exact pullback.lift_snd _ _ _
  refine ⟨t ≫ k,t ▷ Δ[1] ≫ K ≫ v ≫ pullback.snd u q,?_,?_,?_,?_,?_,?_⟩
  · rw [← Category.assoc,jt,Category.assoc,ik,Category.comp_id]
  · rw [Category.assoc,hk,← Category.assoc,tv]; exact pullback.lift_fst _ _ _
  · rw [← Category.assoc,ι₀_comp,Category.assoc,← Category.assoc ι₀,h₀,
      Category.id_comp,← Category.assoc,tv]; exact pullback.lift_snd _ _ _
  · rw [← Category.assoc,ι₁_comp,Category.assoc,← Category.assoc ι₁,h₁]
    simp [ie]
  · rw [Category.assoc,Category.assoc,Category.assoc,← pullback.condition,
      ← Category.assoc v,← Category.assoc K,w,Category.assoc,whiskerRight_fst_assoc,
      ← Category.assoc t,← Category.assoc t,tv]
    simp [q',n,hy]
  · rw [← Category.assoc,← comp_whiskerRight,jt,comp_whiskerRight,Category.assoc,
      ← Category.assoc (i ▷ _),r]
    simp [ie,h]


theorem fibration (hp : Fibration p) (hq : Fibration q) (he : Fibrewise u p q e) :
    Fibration (base u p q e) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro S T i h
  simp only [J,MorphismProperty.iSup_iff] at h
  obtain ⟨n,⟨k⟩⟩ := h
  constructor
  intro z b sq
  let i := Λ[n+1,k].ι
  let m := proj u p q e
  have sq' : CommSq (z ≫ m) i q b := ⟨by rw [Category.assoc]; exact sq.w⟩
  let y := sq'.lift
  have iy : i ≫ y = z ≫ m := sq'.fac_left
  have yq : y ≫ q = b := sq'.fac_right
  let r := pullback.fst b u
  let f := pullback.snd b u
  have pb : IsPullback r f b u := IsPullback.of_hasPullback _ _
  let s := pullback.fst r i
  let j := pullback.snd r i
  have pb' : IsPullback s j r i := IsPullback.of_hasPullback _ _
  have : Mono r := pb.mono_fst_of_mono
  have : Mono s := pb'.mono_fst_of_mono
  have C := cartesian he.choose
  have D := pb'.flip.paste_vert pb
  have w : (s ≫ f) ≫ u = (j ≫ z) ≫ base u p q e := by
    rw [Category.assoc j,sq.w]
    exact D.w.symm
  let x := C.lift _ _ w
  have hx : x ≫ p = s ≫ f := C.lift_fst _ _ _
  have xz : x ≫ includeX he.choose = j ≫ z := C.lift_snd _ _ _
  have xe : x ≫ e = s ≫ r ≫ y := by
    rw [← Category.assoc,pb'.w,Category.assoc,iy,← Category.assoc,← xz,Category.assoc]
    rfl
  obtain ⟨d,H,sd,dp,h₀,h₁,hw,hr⟩ := flexibleLift hp hq he s x (r ≫ y) f xe hx
    (by rw [Category.assoc,yq,pb.w])
  rw [Category.assoc,yq] at hw
  obtain ⟨t,rt,it,tq⟩ := correctOnUnion pb' hq yq iy H h₀ h₁ hw hr
  obtain ⟨l,lv,rl⟩ := glue he.choose pb t d tq dp rt.symm
  have lb : l ≫ base u p q e = b := by unfold base; rw [← Category.assoc,lv,tq]
  refine ⟨⟨l,?_,lb⟩⟩
  change i ≫ l = z
  apply unique D
  · rw [Category.assoc,lb]
  · rw [Category.assoc,lv]; exact it
  · rw [← Category.assoc,← pb'.w,Category.assoc,rl,← Category.assoc,sd,xz]


omit [Mono u] in
private lemma away {a : Δ[0] ⟶ B} (ha : ¬ ∃ c : Δ[0] ⟶ A, c ≫ u = a)
    {i : C} (z : (Δ[0] : Base).obj i) {j : C} (g : i ⟶ j) (x : A.obj j) :
    u.app j x ≠ B.map g (a.app i z) := by
  intro k
  apply ha
  let v : (Δ[0] : Base) ⟶ SSet.stdSimplex.obj j.unop :=
    SSet.stdSimplex.map (SimplexCategory.const _ _ 0)
  refine ⟨v ≫ yonedaEquiv.symm x,?_⟩
  rw [Category.assoc,yonedaEquiv_symm_comp,k,← NatTrans.naturality_apply,
    ← yonedaEquiv_symm_comp,← Category.assoc]
  exact (congrArg (· ≫ a) (show v ≫ yonedaEquiv.symm ((Δ[0] : Base).map g z) = 𝟙 _ from
    stdSimplex.ext₀)).trans (Category.id_comp _)

omit [Mono u] in
private lemma outside (p : X ⟶ A) (q : Y ⟶ B) (e : X ⟶ Y) {a : Δ[0] ⟶ B}
    (ha : ¬ ∃ c : Δ[0] ⟶ A, c ≫ u = a) :
    IsPullback (pullback.fst a (base u p q e))
      (pullback.snd a (base u p q e) ≫ proj u p q e) a q := by
  let b := base u p q e
  let L := pullback.fst a b
  let R := pullback.snd a b
  have W : L ≫ a = (R ≫ proj u p q e) ≫ q := by rw [Category.assoc]; exact pullback.condition
  apply IsPullback.of_forall_isPullback_app
  intro i
  have d := (Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback a b).app i)
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app W i,?_,?_⟩
  · rintro x y ⟨h,k⟩
    refine d.2.1 x y ⟨h,?_⟩
    apply cellExt
    · exact k
    · intro j g t ht _
      have hx : a.app i (L.app i x) = q.app i (R.app i x).y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app W i) x
      exact (away ha (L.app i x) g t (ht.trans (congrArg (B.map g) hx.symm))).elim
  · intro z y h
    have no {j : C} (g : i ⟶ j) (t : A.obj j) :
        u.app j t ≠ B.map g (q.app i y) := by rw [← h]; exact away ha z g t
    let c : Cell u p q e i := {
      y := y
      val := fun g t ht => (no g t ht).elim
      base := fun g t ht => (no g t ht).elim
      cmp := fun g t ht => (no g t ht).elim
      nat := fun g t ht => (no g t ht).elim }
    obtain ⟨x,hx,kx⟩ := d.2.2 z c h
    exact ⟨x,hx,congrArg (fun s : Cell u p q e i => s.y) kx⟩

private lemma equivIso (i : X ≅ Y) : Extension.Equivalence i.hom := by
  refine ⟨i.inv,?_,?_⟩
  · rw [Iso.hom_inv_id]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · rw [Iso.inv_hom_id]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

theorem comparison (he : Fibrewise u p q e) :
    Fibrewise (𝟙 B) (base u p q e) q (proj u p q e) := by
  refine ⟨(Category.comp_id _).symm,fun a => ?_⟩
  by_cases h : ∃ c : Δ[0] ⟶ A, c ≫ u = a
  · obtain ⟨c,rfl⟩ := h
    let D := (IsPullback.of_hasPullback c p).paste_vert (cartesian he.choose)
    have hh := equivPre (he.choose_spec c) D.isoPullback.symm
    apply (show ∀ {l m : pullback (c ≫ u) (base u p q e) ⟶ pullback (c ≫ u) q},
        Extension.Equivalence l → m = l → Extension.Equivalence m from
        fun h e => e.symm ▸ h) hh
    apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · erw [pullback.lift_snd,Category.assoc,pullback.lift_snd]
      have E := D.isoPullback_inv_snd
      rw [← E,Category.assoc,Category.assoc]
      rfl
  · exact equivIso (outside p q e h).isoPullback

end ExtensionObject

theorem extend : Extend := by
  intro A B X Y u hu p q e hp hq he
  have pb := ExtensionObject.cartesian he.choose
  exact ⟨_,_,_,_,pb,rfl,ExtensionObject.fibration hp hq he,
    ExtensionObject.comparison he,ExtensionObject.small u e,extendOrders pb⟩


namespace Coding
variable {p : X ⟶ B} {q : Y ⟶ A} {D : Data B}

/-- An ordinal coordinate on every lift, compatible with all restrictions. -/
structure Chart (p : X ⟶ B) (D : Data B) where
  val : ∀ i, X.obj i → O
  bound : ∀ i x, val i x < D.size i (p.app i x)
  full : ∀ i b a, a < D.size i b → ∃ x, p.app i x = b ∧ val i x = a
  inj : ∀ i x y, p.app i x = p.app i y → val i x = val i y → x = y
  nat : ∀ {i j} (g : i ⟶ j) x, val j (X.map g x) = D.act g (p.app i x) (val i x)

def Chart.pull {u : A ⟶ B} {j : Y ⟶ X} (c : Chart p D) (sq : IsPullback q j u p) :
    Chart q (D.pull u) where
  val i y := c.val i (j.app i y)
  bound i y := by
    change _ < D.size i ((q ≫ u).app i y)
    rw [sq.w]
    exact c.bound _ _
  full i a o h := by
    obtain ⟨x,hx,l⟩ := c.full i (u.app i a) o h
    obtain ⟨y,hy,k⟩ := ((Types.isPullback_iff _ _ _ _).mp (sq.app i)).2.2 a x hx.symm
    exact ⟨y,hy,by rw [k,l]⟩
  inj i x y h k := by
    refine ((Types.isPullback_iff _ _ _ _).mp (sq.app i)).2.1 x y ⟨h,c.inj _ _ _ ?_ k⟩
    change (j ≫ p).app i x = (j ≫ p).app i y
    rw [← sq.w]
    exact congrArg (u.app i) h
  nat g x := by
    rw [j.naturality_apply,c.nat]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _ ) x
    exact congrArg (fun b => D.act g b _) h.symm

theorem Chart.small (c : Chart p D) : SmallLifts p := by
  intro i b
  let enc : {x // p.app i x = b} → Set.Iio (D.size i b) :=
    fun x => ⟨c.val i x.val,by simpa only [x.property,Set.mem_Iio] using c.bound i x.val⟩
  apply small_of_injective (f := fun x => Ordinal.ToType.mk (enc x))
  intro x y e
  exact Subtype.ext (c.inj _ _ _ (x.property.trans y.property.symm)
    (congrArg Subtype.val (Ordinal.ToType.mk.injective e)))

theorem Chart.sectionLift (c : Chart p D) (b : A ⟶ B) (s : SectionOf D b) :
    ∃ l : A ⟶ X, l ≫ p = b ∧ ∀ i x, c.val i (l.app i x) = s.val i x := by
  choose l h k using fun i x => c.full i (b.app i x) _ (s.bound i x)
  let L : A ⟶ X := {
    app := fun i => ↾(l i)
    naturality := by
      intro i j g
      apply ConcreteCategory.hom_ext
      intro x
      apply c.inj
      · change p.app j (l j (A.map g x)) = p.app j (X.map g (l i x))
        rw [h,p.naturality_apply,h,b.naturality_apply]
      · change c.val j (l j (A.map g x)) = c.val j (X.map g (l i x))
        rw [k,c.nat,h,k,s.nat] }
  refine ⟨L,?_,k⟩
  apply NatTrans.ext
  funext i
  exact ConcreteCategory.hom_ext _ _ (h i)

theorem Chart.kan (c : Chart p D) (hp : Fibration p) : Kan D := by
  intro n i b s
  obtain ⟨l,h,k⟩ := c.sectionLift _ s
  have sq : CommSq l Λ[n+1,i].ι p b := ⟨h⟩
  let t := sq.lift
  have w (i : C) (x : (Δ[n+1] : Base).obj i) : p.app i (t.app i x) = b.app i x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right i) x
  refine ⟨⟨fun j x => c.val j (t.app j x),?_,?_⟩,?_⟩
  · intro j x
    rw [← w]; exact c.bound _ _
  · intro j m g x
    rw [t.naturality_apply,c.nat,w]
  · intro j x
    change c.val j ((Λ[n+1,i].ι ≫ sq.lift).app j x) = _
    rw [sq.fac_left,k]

theorem Chart.vertex (c : Chart p D) (b : Δ[0] ⟶ B) (h : Laws (D.pull b)) :
    Nonempty (pullback b p ≅ atPoint (D.pull b) h) := by
  let d := c.pull (IsPullback.of_hasPullback b p)
  have eq (i : C) (x : (Δ[0] : Base).obj i) : x = point i := by
    obtain ⟨⟨n⟩⟩ := i
    apply SSet.stdSimplex.ext
    intro k
    exact (show ∀ x y : Fin 1, x = y by decide) _ _
  let m : pullback b p ⟶ atPoint (D.pull b) h := {
    app := fun i => ↾fun x => ⟨d.val i x,by
      have w := d.bound i x
      rw [eq i ((pullback.fst b p).app i x)] at w
      exact w⟩
    naturality := by
      intro i j g
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      exact (d.nat g x).trans (congrArg (fun z => (D.pull b).act g z _) (eq i _)) }
  have : IsIso m := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro i
    rw [isIso_iff_bijective]
    constructor
    · intro x y e
      exact d.inj i x y ((eq i _).trans (eq i _).symm) (congrArg Subtype.val e)
    · intro y
      obtain ⟨x,_,k⟩ := d.full i (point i) y.val y.property
      exact ⟨x,Subtype.ext k⟩
  exact ⟨asIso m⟩


theorem Chart.matching (c : Chart p D) (u : A ⟶ B) (d : Chart q (D.pull u)) :
    ∃ j : Y ⟶ X, IsPullback q j u p ∧ ∀ i x, c.val i (j.app i x) = d.val i x := by
  obtain ⟨j,h,k⟩ := c.sectionLift (q ≫ u) ⟨d.val,d.bound,d.nat⟩
  change ∀ i x, c.val i (j.app i x) = d.val i x at k
  refine ⟨j,?_,k⟩
  apply IsPullback.of_forall_isPullback_app
  intro i
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app h.symm i,?_,?_⟩
  · rintro x y ⟨h₁,h₂⟩
    exact d.inj i x y h₁ (by rw [← k,← k,h₂])
  · intro a x hx
    have hx' := c.bound i x
    rw [← hx] at hx'
    obtain ⟨y,hy,l⟩ := d.full i a _ hx'
    refine ⟨y,hy,c.inj i _ _ ?_ ((k i y).trans l)⟩
    change (j ≫ p).app i y = _
    rw [h,← hx]
    exact congrArg (u.app i) hy

theorem universalChart (h : Universal π) :
    ∃ U : Family r (Ordered.BG r), (∀ (X : Base) (D : Family r X),
      ∃! f : X ⟶ Ordered.BG r, pull U f = D) ∧ Nonempty (Chart π U.val) := by
  obtain ⟨_,U,hu,e,hp,hn⟩ := h
  refine ⟨U,hu,⟨⟨fun i x => (e i x).2.val,?_,?_,?_,?_⟩⟩⟩
  · intro i x
    rw [hp]; exact (e i x).2.property
  · intro i b a ha
    let z : Σ b, Set.Iio (U.val.size i b) := ⟨b,a,ha⟩
    refine ⟨(e i).symm z,?_,?_⟩
    · rw [hp,Equiv.apply_symm_apply]
    · exact congrArg (fun s => s.2.val) ((e i).apply_symm_apply z)
  · intro i x y h k
    apply (e i).injective
    rw [hp,hp] at h
    generalize e i x = s, e i y = t at *
    rcases s with ⟨s,a⟩
    rcases t with ⟨t,b⟩
    change s = t at h
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext k)
  · intro i j g x
    rw [hp]; exact hn g x

structure Labels (p : X ⟶ B) where
  size : ∀ i, B.obj i → O
  val : ∀ i, X.obj i → O
  bound : ∀ i x, val i x < size i (p.app i x)
  full : ∀ i b a, a < size i b → ∃ x, p.app i x = b ∧ val i x = a
  inj : ∀ i x y, p.app i x = p.app i y → val i x = val i y → x = y

theorem Labels.makeCode (t : Labels p) :
    ∃ (D : Data B) (c : Chart p D), Laws D ∧ D.size = t.size ∧ c.val = t.val := by
  classical
  let act {i j : C} (g : i ⟶ j) (b : B.obj i) (a : O) :=
    if h : a < t.size i b then t.val j (X.map g (t.full i b a h).choose) else 0
  have nat {i j : C} (g : i ⟶ j) (x : X.obj i) :
      t.val j (X.map g x) = act g (p.app i x) (t.val i x) := by
    unfold act
    rw [dite_eq_left (t.bound i x)]
    obtain ⟨h,k⟩ := (t.full i _ _ (t.bound i x)).choose_spec
    rw [t.inj _ _ _ h k]
  refine ⟨⟨t.size,@act⟩,⟨t.val,t.bound,t.full,t.inj,@nat⟩,⟨?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i j g b a h
    obtain ⟨x,rfl,rfl⟩ := t.full i b a h
    change act g _ _ < t.size j _
    rw [← nat,← p.naturality_apply]
    exact t.bound _ _
  · intro i j g b a h
    exact dite_eq_right h
  · intro i b a h
    obtain ⟨x,rfl,rfl⟩ := t.full i b a h
    exact (nat (𝟙 i) x).symm.trans (by simp)
  · intro i j k g l b a h
    obtain ⟨x,rfl,rfl⟩ := t.full i b a h
    change act (g ≫ l) _ _ = act l _ (act g _ _)
    rw [← nat,← nat,← p.naturality_apply,← nat]
    simp


variable {u : A ⟶ B} [Mono u] {j : Y ⟶ X} {F : Data A}

private lemma labelsAt (sq : IsPullback q j u p) (sm : SmallLifts p)
    (c : Chart q F) (i : C) (b : B.obj i) :
    ∃ (n : O) (v : X.obj i → O),
      (∀ x, p.app i x = b → v x < n) ∧
      (∀ a, a < n → ∃ x, p.app i x = b ∧ v x = a) ∧
      (∀ x y, p.app i x = b → p.app i y = b → v x = v y → x = y) ∧
      (∀ a, u.app i a = b → n = F.size i a) ∧
      ∀ y, p.app i (j.app i y) = b → v (j.app i y) = c.val i y := by
  classical
  have iu := (CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (u.app i))
  have ij := (CategoryTheory.mono_iff_injective _).mp
    (NatTrans.mono_iff_mono_app _ |>.mp sq.mono_snd_of_mono i)
  have w (y : Y.obj i) : u.app i (q.app i y) = p.app i (j.app i y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w i) y
  by_cases h : ∃ a, u.app i a = b
  · obtain ⟨a,rfl⟩ := h
    let v := Function.extend (j.app i) (c.val i) (fun _ => 0)
    have V (y : Y.obj i) : v (j.app i y) = c.val i y := ij.extend_apply _ _ y
    have pre (x : X.obj i) (hx : p.app i x = u.app i a) :=
      ((Types.isPullback_iff _ _ _ _).mp (sq.app i)).2.2 a x hx.symm
    refine ⟨F.size i a,v,?_,?_,?_,fun b h => congrArg (F.size i) (iu h).symm,fun y _ => V y⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := pre x hx
      rw [V,← hy]; exact c.bound i y
    · intro o ho
      obtain ⟨y,hy,hv⟩ := c.full i a o ho
      exact ⟨j.app i y,by rw [← w,hy],(V y).trans hv⟩
    · intro x y hx hy eq
      obtain ⟨z,hz,rfl⟩ := pre x hx
      obtain ⟨t,ht,rfl⟩ := pre y hy
      rw [V,V] at eq
      rw [c.inj _ _ _ (hz.trans ht.symm) eq]
  · let S := {x // p.app i x = b}
    have : Small.{0} S := sm i b
    let R := (WellOrderingRel : Shrink.{0} S → Shrink S → Prop)
    let l := (equivShrink.{0} S).trans (Ordinal.enum R).symm.toEquiv
    let v (x : X.obj i) := if h : p.app i x = b then (l ⟨x,h⟩).val else 0
    refine ⟨Ordinal.type R,v,?_,?_,?_,fun a ha => (h ⟨a,ha⟩).elim,
      fun y hy => (h ⟨_,(w y).trans hy⟩).elim⟩
    · intro x hx
      unfold v
      rw [dite_eq_left hx]
      exact (l ⟨x,hx⟩).property
    · intro o ho
      obtain ⟨x,hx⟩ := l.surjective ⟨o,ho⟩
      exact ⟨x.val,x.property,by unfold v; rw [dite_eq_left x.property]; exact congrArg Subtype.val hx⟩
    · intro x y hx hy e
      unfold v at e
      rw [dite_eq_left hx,dite_eq_left hy] at e
      exact congrArg Subtype.val (l.injective (Subtype.ext e))

theorem relativeCode (sq : IsPullback q j u p) (sm : SmallLifts p)
    (c : Chart q F) (hf : Laws F) :
    ∃ (D : Data B) (d : Chart p D), Laws D ∧ D.pull u = F ∧
      ∀ i y, d.val i (j.app i y) = c.val i y := by
  choose sz v h₁ h₂ h₃ h₄ h₅ using labelsAt sq sm c
  let t : Labels p := {
    size := sz
    val := fun i x => v i (p.app i x) x
    bound := fun i x => h₁ i _ x rfl
    full := by
      intro i b a h
      obtain ⟨x,hx,k⟩ := h₂ i b a h
      exact ⟨x,hx,by rw [hx,k]⟩
    inj := by
      intro i x y h k
      rw [h] at k
      exact h₃ i _ x y h rfl k }
  obtain ⟨D,d,l,ds,dv⟩ := t.makeCode
  have hval (i : C) (y : Y.obj i) : d.val i (j.app i y) = c.val i y := by
    rw [dv]; exact h₅ i _ y rfl
  have hs (i : C) (a : A.obj i) : D.size i (u.app i a) = F.size i a := by
    rw [ds]; exact h₄ i _ a rfl
  refine ⟨D,d,l,?_,hval⟩
  have ha {i k : C} (g : i ⟶ k) (a : A.obj i) (o : O) :
      D.act g (u.app i a) o = F.act g a o := by
    by_cases h : o < F.size i a
    · obtain ⟨y,rfl,rfl⟩ := c.full i a o h
      have w : u.app i (q.app i y) = p.app i (j.app i y) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app sq.w i) y
      rw [← c.nat,← hval,← hval,j.naturality_apply,d.nat,w]
    · rw [hf.outside g a o h,l.outside g _ o (by rwa [hs])]
  have extD {s t : Data A} (e : s.size = t.size)
      (k : ∀ {i j} (g : i ⟶ j) a o, s.act g a o = t.act g a o) : s = t := by
    cases s; cases t; congr
    funext i j g a o
    exact k g a o
  exact extD (funext fun i => funext (hs i)) ha


theorem sameTypeOfIso (i : X ≅ Y) (h : SameType Y Z) : SameType X Z := by
  obtain ⟨e,k,H,K⟩ := h
  exact ⟨_,equivPre (e := e) ⟨k,H,K⟩ i⟩

theorem sphereFibre (h : Universal π) (a : Δ[0] ⟶ Ordered.BG r) :
    SameType (pullback a π) (Sphere r) := by
  obtain ⟨U,_,⟨c⟩⟩ := universalChart h
  obtain ⟨i⟩ := c.vertex a (U.property.localLaw _ a)
  exact sameTypeOfIso i (U.property.sphere a)

theorem classifyRelative (h : Universal π) (sq : IsPullback q j u p)
    {l : Y ⟶ E} {a : A ⟶ Ordered.BG r} (old : IsPullback q l a π)
    (hp : Fibration p) (sm : SmallLifts p)
    (sp : ∀ b : Δ[0] ⟶ B, SameType (pullback b p) (Sphere r)) :
    ∃ (f : B ⟶ Ordered.BG r) (t : X ⟶ E),
      IsPullback p t f π ∧ u ≫ f = a ∧ j ≫ t = l := by
  obtain ⟨U,hu,⟨c⟩⟩ := universalChart h
  obtain ⟨D,d,laws,de,hv⟩ := relativeCode sq sm (c.pull old) (global r _ (pull U a)).1
  have hd : Good r D := by
    apply good_of_global D laws (d.kan hp)
    intro b hb
    obtain ⟨i⟩ := d.vertex b hb
    exact sameTypeOfIso i.symm (sp b)
  obtain ⟨f,hf,_⟩ := hu B ⟨D,hd⟩
  have eq : U.val.pull f = D := congrArg Subtype.val hf
  subst D
  have uf : u ≫ f = a := (hu A (pull U a)).unique (Subtype.ext de) rfl
  obtain ⟨t,ht,kt⟩ := c.matching f d
  refine ⟨f,t,ht,uf,?_⟩
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro y
  apply c.inj
  · have e : (j ≫ t) ≫ π = l ≫ π := by
      rw [Category.assoc,← ht.w,← Category.assoc,← sq.w,Category.assoc,uf,old.w]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e i) y
  · exact (kt _ _).trans (hv i y)

end Coding


section ClassifiedExtension
variable {u : A ⟶ B} {a : A ⟶ Ordered.BG r}

private theorem toPullback {p : X ⟶ A} {e : X ⟶ E}
    (he : Fibrewise (u ≫ g) p π e) :
    ∃ m : X ⟶ pullback g π, Fibrewise u p (pullback.fst g π) m ∧
      m ≫ pullback.snd g π = e := by
  let m := pullback.lift (f := g) (g := π) (p ≫ u) e
    (by rw [Category.assoc,he.choose])
  refine ⟨m,⟨pullback.lift_fst _ _ _,fun b => ?_⟩,pullback.lift_snd _ _ _⟩
  let R := pullbackRightPullbackFstIso g π (b ≫ u)
  have h := ExtensionObject.equivPost (he.choose_spec b) R.symm
  apply (show ∀ {l t : pullback b p ⟶ pullback (b ≫ u) (pullback.fst g π)},
      Extension.Equivalence l → t = l → Extension.Equivalence t from
      fun h e => e.symm ▸ h) h
  apply pullback.hom_ext
  · exact stdSimplex.ext₀
  · rw [pullback.lift_snd,Category.assoc]
    apply pullback.hom_ext
    · simp [R,m]
      erw [pullback.lift_fst_assoc]
      rw [pullback.condition_assoc]
    · simp [R,m]
      erw [pullback.lift_snd]

theorem extendComparison (h : Universal π) (u : A ⟶ B) [Mono u] (a : A ⟶ Ordered.BG r)
    (g : B ⟶ Ordered.BG r) (e : Comp π a) (he : IsComparison e (u ≫ g)) :
    ∃ (f : B ⟶ Ordered.BG r) (t : Comp π f) (w : u ≫ f = a),
      t ≫ π = pullback.fst f π ≫ g ∧ incl π u w ≫ t = e := by
  obtain ⟨U,_,⟨c⟩⟩ := Coding.universalChart h
  let p := pullback.fst a π
  let q := pullback.fst g π
  obtain ⟨m,hm,me⟩ := toPullback (u := u) (g := g) he
  let s := ExtensionObject.base u p q m
  let v := ExtensionObject.proj u p q m
  let i := ExtensionObject.includeX hm.choose
  have pb : IsPullback p i u s := ExtensionObject.cartesian hm.choose
  have hp := pullbackFibration h.1 a
  have hq := pullbackFibration h.1 g
  have hs : Fibration s := ExtensionObject.fibration hp hq hm
  have sm : SmallLifts s := ExtensionObject.small u m
    (c.pull (IsPullback.of_hasPullback a π)).small (c.pull (IsPullback.of_hasPullback g π)).small
  have sp (b : Δ[0] ⟶ B) : SameType (pullback b s) (Sphere r) := by
    by_cases hb : ∃ d : Δ[0] ⟶ A, d ≫ u = b
    · obtain ⟨d,rfl⟩ := hb
      exact Coding.sameTypeOfIso ((IsPullback.of_hasPullback d p).paste_vert pb).isoPullback.symm
        (Coding.sameTypeOfIso (pullbackRightPullbackFstIso a π d) (Coding.sphereFibre h _))
    · exact Coding.sameTypeOfIso (ExtensionObject.outside p q m hb).isoPullback
        (Coding.sameTypeOfIso (pullbackRightPullbackFstIso g π b) (Coding.sphereFibre h _))
  obtain ⟨f,t,pt,w,it⟩ := Coding.classifyRelative h pb (IsPullback.of_hasPullback a π) hs sm sp
  let L := pt.isoPullback
  have il : i ≫ L.hom = incl π u w := by
    apply pullback.hom_ext
    · rw [Category.assoc,pt.isoPullback_hom_fst,← pb.w,incl,pullback.lift_fst]
    · rw [Category.assoc,pt.isoPullback_hom_snd,it,incl,pullback.lift_snd]
  refine ⟨f,L.inv ≫ v ≫ pullback.snd g π,w,?_,?_⟩
  · rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc v,
      ← Category.assoc]
    exact congrArg (· ≫ g) pt.isoPullback_inv_fst
  · rw [← il,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc]
    exact me

end ClassifiedExtension


section Cone
/-- A pointed contraction through a common upper map. -/
structure ConeAt (v : Δ[0] ⟶ B) where
  H : B ⊗ Δ[1] ⟶ B
  K : B ⊗ Δ[1] ⟶ B
  start : ι₀ ≫ H = 𝟙 B
  stop : ι₀ ≫ K = stdSimplex.isTerminalObj₀.from B ≫ v
  meet : ι₁ ≫ H = ι₁ ≫ K
  fixH : v ▷ Δ[1] ≫ H = fst _ _ ≫ v
  fixK : v ▷ Δ[1] ≫ K = fst _ _ ≫ v

theorem conePullback {v : Δ[0] ⟶ B} (c : ConeAt v)
    {a : A ⟶ Δ[0]} {i : A ⟶ X} {p : X ⟶ B}
    (sq : IsPullback a i v p) (hp : Fibration p) : anodyneExtensions i := by
  have : Mono v := ⟨fun _ _ _ => stdSimplex.ext₀⟩
  have : Mono i := sq.mono_snd_of_mono
  have rel (H : B ⊗ Δ[1] ⟶ B) (e : v ▷ Δ[1] ≫ H = fst _ _ ≫ v) :
      (fst _ _ ≫ i) ≫ p = i ▷ Δ[1] ≫ p ▷ Δ[1] ≫ H := by
    rw [Category.assoc,← sq.w,← Category.assoc (i ▷ _),← comp_whiskerRight,
      ← sq.w,comp_whiskerRight,Category.assoc,e,whiskerRight_fst_assoc]
  obtain ⟨H,h₀,rh,h⟩ := liftFromStart (i := i) hp (𝟙 X) (fst _ _ ≫ i) (p ▷ Δ[1] ≫ c.H)
    (by rw [Category.comp_id,← Category.assoc,ι₀_fst,Category.id_comp])
    (by rw [Category.id_comp,← Category.assoc,ι₀_comp,Category.assoc,c.start,Category.comp_id])
    (rel _ c.fixH)
  obtain ⟨K,k₁,rk,k⟩ := liftFromFinish (i := i) hp (ι₁ ≫ H) (fst _ _ ≫ i) (p ▷ Δ[1] ≫ c.K)
    (by rw [← Category.assoc,← ι₁_comp,Category.assoc,rh])
    (by rw [Category.assoc,h,← Category.assoc,ι₁_comp,Category.assoc,c.meet,
      ← Category.assoc ι₁,ι₁_comp,Category.assoc])
    (rel _ c.fixK)
  have w : (p ≫ stdSimplex.isTerminalObj₀.from B) ≫ v = (ι₀ ≫ K) ≫ p := by
    rw [Category.assoc,Category.assoc,k,← Category.assoc ι₀,ι₀_comp,Category.assoc,c.stop]
  let d := sq.lift _ _ w
  have hd : d ≫ i = ι₀ ≫ K := sq.lift_snd _ _ _
  have id : i ≫ d = 𝟙 _ := by
    rw [← cancel_mono i,Category.assoc,hd,← Category.assoc,← ι₀_comp,Category.assoc,rk,
      ← Category.assoc,ι₀_fst,Category.id_comp]
  intro E Y q hq
  rw [← HomotopicalAlgebra.fibration_iff] at hq
  constructor
  intro f g s
  obtain ⟨L,_,rl,l⟩ := liftFromStart (i := i) hq (d ≫ f) (fst _ _ ≫ f) (K ≫ g)
    (by rw [← Category.assoc,id,← Category.assoc,ι₀_fst])
    (by rw [Category.assoc,s.w,← Category.assoc,hd,Category.assoc])
    (by rw [Category.assoc,s.w,← Category.assoc (i ▷ _),rk,Category.assoc])
  obtain ⟨M,_,rm,m⟩ := liftFromFinish (i := i) hq (ι₁ ≫ L) (fst _ _ ≫ f) (H ≫ g)
    (by rw [← Category.assoc,← ι₁_comp,Category.assoc,rl])
    (by rw [Category.assoc,l,← Category.assoc,k₁,Category.assoc])
    (by rw [Category.assoc,s.w,← Category.assoc (i ▷ _),rh,Category.assoc])
  exact ⟨⟨ι₀ ≫ M,by rw [← Category.assoc,← ι₀_comp,Category.assoc,rm,← Category.assoc,
    ι₀_fst,Category.id_comp],by rw [Category.assoc,m,← Category.assoc,h₀,Category.id_comp]⟩⟩

theorem coneComparison (h : Universal π) (f : B ⟶ Ordered.BG r) {v : Δ[0] ⟶ B}
    (c : ConeAt v) :
    ∃ t : Comp π f, IsComparison t (stdSimplex.isTerminalObj₀.from B ≫ v ≫ f) := by
  let g := stdSimplex.isTerminalObj₀.from B ≫ v ≫ f
  have w : v ≫ g = v ≫ f := by
    unfold g
    rw [← Category.assoc,show v ≫ stdSimplex.isTerminalObj₀.from B = 𝟙 _ from stdSimplex.ext₀,
      Category.id_comp]
  let i := incl π v (rfl : v ≫ f = v ≫ f)
  have hi := conePullback c (inclPullback (π := π) (f := f) v rfl) (pullbackFibration h.1 f)
  have hj := conePullback c (inclPullback (π := π) v w) (pullbackFibration h.1 g)
  have := hi π ((HomotopicalAlgebra.fibration_iff π).mp h.1)
  have s : CommSq (pullback.snd (v ≫ f) π) i π (pullback.fst f π ≫ g) := by
    constructor
    unfold i incl
    rw [pullback.lift_fst_assoc,Category.assoc,w,pullback.condition]
  refine ⟨s.lift,fibrewiseFromCommon (pullbackFibration h.1 f) h.1 s.fac_right hi hj ?_ ?_⟩
  · simp [incl,g]
  · exact s.fac_left.trans (pullback.lift_snd _ _ _).symm


variable {n : ℕ} (k : Fin (n+2))

private def tip : (Δ[0] : Base) ⟶ (Λ[n+1,k] : Base) where
  app i := ↾fun _ => ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ k), by
    obtain ⟨⟨m⟩⟩ := i
    obtain ⟨l,hl⟩ := exists_ne k
    apply (mem_horn_iff_notMem_range _ _).mpr
    exact ⟨l,hl,fun ⟨_,h⟩ => hl h.symm⟩⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private def sweepMap {m : ℕ} (b : Bool) (x : Fin (m+1) →o Fin (n+2))
    (t : Fin (m+1) →o Fin 2) : Fin (m+1) →o Fin (n+2) where
  toFun i := if t i = 0 then (if b then k else x i) else max (x i) k
  monotone' := by
    intro i j h
    have ht := t.monotone h
    have hx := x.monotone h
    dsimp only
    by_cases hj : t j = 0
    · have hi := le_antisymm (ht.trans hj.le) (Fin.zero_le _)
      rw [ite_eq_left hi,ite_eq_left hj]
      split
      · exact le_rfl
      · exact hx
    · rw [ite_eq_right hj]
      split
      · split
        · exact le_max_right _ _
        · exact hx.trans (le_max_left _ _)
      · exact max_le_max hx le_rfl

private def sweep (b : Bool) : (Λ[n+1,k] : Base) ⊗ Δ[1] ⟶ (Λ[n+1,k] : Base) where
  app m := ↾fun z => ⟨stdSimplex.objMk
    (sweepMap k b (stdSimplex.asOrderHom z.1.val) (stdSimplex.asOrderHom z.2)),by
      obtain ⟨⟨m⟩⟩ := m
      obtain ⟨l,hl,hn⟩ := (mem_horn_iff_notMem_range z.1.val k).mp z.1.property
      apply (mem_horn_iff_notMem_range _ _).mpr
      refine ⟨l,hl,?_⟩
      rintro ⟨i,hi⟩
      have ne : z.1.val i ≠ l := fun e => hn ⟨i,e⟩
      change (if z.2 i = 0 then (if b then k else z.1.val i) else max (z.1.val i) k) = l at hi
      split_ifs at hi
      · exact hl hi.symm
      · exact ne hi
      · exact (max_choice (z.1.val i) k).elim (fun h => ne (h.symm.trans hi))
          (fun h => hl (hi.symm.trans h))⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private lemma sweepFix (b : Bool) :
    tip k ▷ Δ[1] ≫ sweep k b = fst _ _ ≫ tip k := by
  apply NatTrans.ext
  funext i
  obtain ⟨⟨i⟩⟩ := i
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t⟩
  apply Subtype.ext
  apply SSet.stdSimplex.ext
  intro j
  change (if t j = 0 then (if b then k else k) else max k k) = k
  simp

private def hornCone : ConeAt (tip k) where
  H := sweep k false
  K := sweep k true
  start := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨m⟩⟩ := m
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro j
    rfl
  stop := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  meet := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  fixH := sweepFix k false
  fixK := sweepFix k true

theorem horns : Horns := by
  intro r
  obtain ⟨E,π,h⟩ := realization r
  rw [KanComplex,isFibrant_iff,SSet.modelCategoryQuillen.fibration_iff]
  intro S T i hi
  simp only [J,MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨k⟩⟩ := hi
  constructor
  intro a b _
  obtain ⟨t,ht⟩ := coneComparison h a (hornCone k)
  let g := stdSimplex.isTerminalObj₀.from (Δ[n+1] : Base) ≫ tip k ≫ a
  have w : Λ[n+1,k].ι ≫ g = stdSimplex.isTerminalObj₀.from _ ≫ tip k ≫ a := by
    unfold g
    rw [← Category.assoc]
    exact congrArg (· ≫ tip k ≫ a) stdSimplex.ext₀
  obtain ⟨f,_,hf,_⟩ := extendComparison h Λ[n+1,k].ι a g t (by rw [w]; exact ht)
  exact ⟨⟨f,hf,terminalIsTerminal.hom_ext _ _⟩⟩

end Cone

end IndexGeometry.TOP08.FamilyExtension
namespace IndexGeometry.TOP08.FamilyExtension
open Ordered Extension
set_option backward.isDefEq.respectTransparency false

variable {A B X Y Z E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
    {f g : B ⟶ Ordered.BG r}


/-- A map of the lifts over one simplex, between two named families. -/
structure Rule (π : E ⟶ Ordered.BG r) (i : C) where
  src : (Ordered.BG r).obj i
  dst : (Ordered.BG r).obj i
  val : ∀ z, π.app i z = src → E.obj i
  over : ∀ z h, π.app i (val z h) = dst

structure Follows {i j : C} (l : i ⟶ j) (a : Rule π i) (b : Rule π j) : Prop where
  src : b.src = (Ordered.BG r).map l a.src
  dst : b.dst = (Ordered.BG r).map l a.dst
  val : ∀ z h k, b.val (E.map l z) k = E.map l (a.val z h)

structure Diagram (π : E ⟶ Ordered.BG r) (B : Base) where
  cell : ∀ i, B.obj i → Rule π i
  nat : ∀ {i j} (l : i ⟶ j) x, Follows l (cell i x) (cell j (B.map l x))

namespace Diagram

theorem ext {D F : Diagram π B} (h : ∀ i x, D.cell i x = F.cell i x) : D = F := by
  cases D; cases F; congr
  exact funext fun i => funext (h i)

def src (D : Diagram π B) : B ⟶ Ordered.BG r where
  app i := ↾fun x => (D.cell i x).src
  naturality _ _ l := ConcreteCategory.hom_ext _ _ fun x => (D.nat l x).src

def dst (D : Diagram π B) : B ⟶ Ordered.BG r where
  app i := ↾fun x => (D.cell i x).dst
  naturality _ _ l := ConcreteCategory.hom_ext _ _ fun x => (D.nat l x).dst

def res (D : Diagram π B) (u : A ⟶ B) : Diagram π A where
  cell i x := D.cell i (u.app i x)
  nat l x := by rw [u.naturality_apply]; exact D.nat l _

lemma res_res (D : Diagram π B) (u : A ⟶ B) (v : X ⟶ A) :
    (D.res u).res v = D.res (v ≫ u) := rfl

lemma src_res (D : Diagram π B) (u : A ⟶ B) : (D.res u).src = u ≫ D.src := rfl
lemma dst_res (D : Diagram π B) (u : A ⟶ B) : (D.res u).dst = u ≫ D.dst := rfl

def hom (D : Diagram π B) : Comp π D.src where
  app i := ↾fun x => (D.cell i ((pullback.fst D.src π).app i x)).val
    ((pullback.snd D.src π).app i x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsPullback.of_hasPullback D.src π).w.symm i) x)
  naturality i j l := by
    apply ConcreteCategory.hom_ext
    intro x
    dsimp
    simp only [NatTrans.naturality_apply]
    exact (D.nat l _).val _ _ _

lemma over (D : Diagram π B) : D.hom ≫ π = pullback.fst D.src π ≫ D.dst := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  exact (D.cell i ((pullback.fst D.src π).app i x)).over _ _

private lemma res_hom (D : Diagram π B) (u : A ⟶ B) :
    (D.res u).hom = restrictComp D.hom u := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  let t := incl π u (rfl : u ≫ D.src = u ≫ D.src)
  have e : (pullback.fst D.src π).app i (t.app i x) =
      u.app i ((pullback.fst (u ≫ D.src) π).app i x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show t ≫ pullback.fst D.src π = _ from
      pullback.lift_fst _ _ _) i) x
  have l : (pullback.snd D.src π).app i (t.app i x) = (pullback.snd (u ≫ D.src) π).app i x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show t ≫ pullback.snd D.src π = _ from
      pullback.lift_snd _ _ _) i) x
  have aux (b b' : B.obj i) (z z' : E.obj i) (eb : b = b') (ez : z = z') h k :
      (D.cell i b).val z h = (D.cell i b').val z' k := by subst b' z'; rfl
  exact aux _ _ _ _ e.symm l.symm _ _


private def pair (f : B ⟶ Ordered.BG r) (i : C) (x : B.obj i) (z : E.obj i)
    (h : π.app i z = f.app i x) : (pullback f π).obj i :=
  (((Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f π).app i)).2.2 x z h.symm).choose

@[simp] private lemma pair_fst (f : B ⟶ Ordered.BG r) (i : C) (x : B.obj i) (z : E.obj i)
    (h : π.app i z = f.app i x) : (pullback.fst f π).app i (pair f i x z h) = x :=
  (((Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f π).app i)).2.2 x z h.symm).choose_spec.1

@[simp] private lemma pair_snd (f : B ⟶ Ordered.BG r) (i : C) (x : B.obj i) (z : E.obj i)
    (h : π.app i z = f.app i x) : (pullback.snd f π).app i (pair f i x z h) = z :=
  (((Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f π).app i)).2.2 x z h.symm).choose_spec.2

def ofHom (e : Comp π f) (w : e ≫ π = pullback.fst f π ≫ g) : Diagram π B where
  cell i x := {
    src := f.app i x
    dst := g.app i x
    val := fun z h => e.app i (pair f i x z h)
    over := by
      intro z h
      change (e ≫ π).app i (pair f i x z h) = _
      rw [w]
      exact congrArg (g.app i) (pair_fst f i x z h) }
  nat {i j} l x := by
    refine ⟨f.naturality_apply l x,g.naturality_apply l x,?_⟩
    intro z h k
    rw [← e.naturality_apply]
    apply congrArg (e.app j)
    apply ((Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f π).app j)).2.1
    constructor <;> simp [NatTrans.naturality_apply]

lemma ofHom_hom (e : Comp π f) (w : e ≫ π = pullback.fst f π ≫ g) : (ofHom e w).hom = e := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  apply congrArg (e.app i)
  apply ((Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f π).app i)).2.1
  exact ⟨pair_fst _ _ _ _ _,pair_snd _ _ _ _ _⟩

lemma eq_ofHom (D : Diagram π B) : ofHom D.hom D.over = D := by
  apply ext
  intro i x
  have eq (z : E.obj i) (h : π.app i z = D.src.app i x) :
      ((ofHom D.hom D.over).cell i x).val z h = (D.cell i x).val z h := by
    dsimp [ofHom,hom]
    simp only [pair_fst,pair_snd]
  have aux (s t : Rule π i) (a : s.src = t.src) (b : s.dst = t.dst)
      (k : ∀ z h l, s.val z h = t.val z l) : s = t := by
    rcases s with ⟨s,d,v,_⟩
    rcases t with ⟨t,c,w,_⟩
    dsimp at a b
    subst t c
    have l : v = w := funext fun z => funext fun h => k z h h
    subst w
    rfl
  exact aux _ _ rfl rfl (fun z h _ => eq z h)

lemma res_eq {a b : A ⟶ Ordered.BG r} (D : Diagram π B) (u : A ⟶ B)
    (h : u ≫ D.src = a) (k : u ≫ D.dst = b)
    (e : Comp π a) (w : e ≫ π = pullback.fst a π ≫ b) :
    D.res u = ofHom e w ↔ incl π u h ≫ D.hom = e := by
  subst a b
  change _ ↔ restrictComp D.hom u = e
  rw [← res_hom]
  constructor
  · rintro H
    exact (congrArg (fun z : Diagram π A => HEq z.hom e) H).mpr (heq_of_eq (ofHom_hom e w)) |>
      eq_of_heq
  · rintro rfl
    exact (eq_ofHom _).symm

lemma ofHom_res {a b : A ⟶ Ordered.BG r} {s : Comp π f} {t : Comp π a}
    {u : A ⟶ B} {w : s ≫ π = pullback.fst f π ≫ g} {v : t ≫ π = pullback.fst a π ≫ b}
    (h : u ≫ f = a) (k : u ≫ g = b) (e : incl π u h ≫ s = t) :
    (ofHom s w).res u = ofHom t v := by
  apply (res_eq (ofHom s w) u h k _ v).mpr
  rw [ofHom_hom,e]

def Good (D : Diagram π B) := IsComparison D.hom D.dst

lemma good_ofHom {e : Comp π f} {w : e ≫ π = pullback.fst f π ≫ g}
    (he : IsComparison e g) : (ofHom e w).Good := by
  unfold Good
  rw [ofHom_hom]
  exact he



def arrow (D : Diagram π B) : pullback D.src π ⟶ pullback D.dst π :=
  pullback.lift (pullback.fst D.src π) D.hom D.over.symm

lemma good_iff (D : Diagram π B) :
    D.Good ↔ ∀ a : Δ[0] ⟶ B, Extension.Equivalence (D.res a).arrow := by
  have fac (a : Δ[0] ⟶ B) (w : D.hom ≫ π = pullback.fst D.src π ≫ D.dst) :
      pullback.lift (f := a ≫ D.dst) (g := π) (pullback.fst a (pullback.fst D.src π))
        (pullback.snd a (pullback.fst D.src π) ≫ D.hom)
        (by rw [Category.assoc,pullback.condition_assoc,w]) =
      (pullbackRightPullbackFstIso D.src π a).hom ≫ (D.res a).arrow := by
    apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · unfold arrow
      erw [pullback.lift_snd,Category.assoc,pullback.lift_snd]
      rw [res_hom]
      unfold restrictComp
      rw [← Category.assoc (pullbackRightPullbackFstIso _ _ _).hom]
      congr 1
      apply pullback.hom_ext <;> simp [incl,pullback.condition]
  constructor
  · rintro ⟨w,h⟩ a
    have k := h a
    rw [fac a w] at k
    simpa only [Iso.symm_hom,Iso.inv_hom_id_assoc] using
      equivPre k (pullbackRightPullbackFstIso D.src π a).symm
  · intro h
    refine ⟨D.over,fun a => ?_⟩
    rw [fac a D.over]
    exact equivPre (h a) _

lemma fill (hπ : Universal π) (u : A ⟶ B) [Mono u] (D : Diagram π A)
    (hd : D.Good) (g : B ⟶ Ordered.BG r) (w : u ≫ g = D.dst) :
    ∃ F : Diagram π B, F.res u = D ∧ F.dst = g := by
  obtain ⟨f,t,h,k,l⟩ := extendComparison hπ u D.src g D.hom (by rw [w]; exact hd)
  exact ⟨ofHom t k,(ofHom_res (w := k) (v := D.over) h w l).trans (eq_ofHom D),rfl⟩

def identity (π : E ⟶ Ordered.BG r) (f : B ⟶ Ordered.BG r) : Diagram π B :=
  ofHom (pullback.snd f π) pullback.condition.symm

lemma identity_res (π : E ⟶ Ordered.BG r) (f : B ⟶ Ordered.BG r) (u : A ⟶ B) :
    (identity π f).res u = identity π (u ≫ f) :=
  ofHom_res rfl rfl (pullback.lift_snd _ _ _)

lemma identity_good (π : E ⟶ Ordered.BG r) (f : B ⟶ Ordered.BG r) : (identity π f).Good := by
  rw [good_iff]
  intro a
  rw [identity_res]
  have eq : ∀ {A : Base} (g : A ⟶ Ordered.BG r), (identity π g).arrow = 𝟙 _ := by
    intro A g
    unfold arrow identity
    apply pullback.hom_ext
    · rw [pullback.lift_fst,Category.id_comp]; rfl
    · erw [pullback.lift_snd,Category.id_comp]; exact ofHom_hom _ _
  rw [eq]
  refine ⟨𝟙 _,?_,?_⟩ <;> rw [Category.id_comp] <;> exact ⟨RelativeMorphism.Homotopy.refl _⟩


end Diagram

/-- Three faces with disjoint ends and specified overlaps. -/
structure Cover (a b : B ⟶ X) (s : Y ⟶ X) (u : A ⟶ B) (l m : A ⟶ Y) : Prop where
  ia : Mono a
  ib : Mono b
  is : Mono s
  cover : ∀ i (x : X.obj i), (∃ y, a.app i y = x) ∨ (∃ y, b.app i y = x) ∨ (∃ y, s.app i y = x)
  disj : ∀ i y z, a.app i y ≠ b.app i z
  left : ∀ i y z, a.app i y = s.app i z → ∃ t, u.app i t = y ∧ l.app i t = z
  right : ∀ i y z, b.app i y = s.app i z → ∃ t, u.app i t = y ∧ m.app i t = z

namespace Cover
variable {a b : B ⟶ X} {s : Y ⟶ X} {u : A ⟶ B} {l m : A ⟶ Y}
    (h : Cover a b s u l m)
include h

theorem hom_ext {f g : X ⟶ Z} (ha : a ≫ f = a ≫ g) (hb : b ≫ f = b ≫ g)
    (hs : s ≫ f = s ≫ g) : f = g := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  rcases h.cover i x with ⟨y,rfl⟩ | ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha i) y
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb i) y
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs i) y

theorem ext {D F : Diagram π X} (ha : D.res a = F.res a) (hb : D.res b = F.res b)
    (hs : D.res s = F.res s) : D = F := by
  apply Diagram.ext
  intro i x
  rcases h.cover i x with ⟨y,rfl⟩ | ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact congrArg (fun D => D.cell i y) ha
  · exact congrArg (fun D => D.cell i y) hb
  · exact congrArg (fun D => D.cell i y) hs

theorem glue (D F : Diagram π B) (T : Diagram π Y)
    (hl : D.res u = T.res l) (hm : F.res u = T.res m) :
    ∃ W : Diagram π X, W.res a = D ∧ W.res b = F ∧ W.res s = T := by
  have compatible {d : B ⟶ X} {v : A ⟶ Y} {P : Diagram π B}
      (h : ∀ i y z, d.app i y = s.app i z → ∃ t, u.app i t = y ∧ v.app i t = z)
      (k : P.res u = T.res v) (i : C) (y : B.obj i) (z : Y.obj i)
      (e : d.app i y = s.app i z) : P.cell i y = T.cell i z := by
    obtain ⟨t,rfl,rfl⟩ := h i y z e
    exact congrArg (fun D => D.cell i t) k
  have gl := compatible h.left hl
  have gr := compatible h.right hm
  have all (i : C) (x : X.obj i) : ∃ d : Rule π i,
      (∀ y, a.app i y = x → d = D.cell i y) ∧
      (∀ y, b.app i y = x → d = F.cell i y) ∧
      (∀ y, s.app i y = x → d = T.cell i y) := by
    have ia := (CategoryTheory.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h.ia i)
    have ib := (CategoryTheory.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h.ib i)
    have is' := (CategoryTheory.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h.is i)
    rcases h.cover i x with ⟨y,rfl⟩ | ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨D.cell i y,fun z e => congrArg _ (ia e).symm,fun z e => (h.disj i y z e.symm).elim,
        fun z e => gl i y z e.symm⟩
    · exact ⟨F.cell i y,fun z e => (h.disj i z y e).elim,fun z e => congrArg _ (ib e).symm,
        fun z e => gr i y z e.symm⟩
    · exact ⟨T.cell i y,fun z e => (gl i z y e).symm,fun z e => (gr i z y e).symm,
        fun z e => congrArg _ (is' e).symm⟩
  choose d da db ds using all
  have ea (i : C) y := da i _ y rfl
  have eb (i : C) y := db i _ y rfl
  have es (i : C) y := ds i _ y rfl
  refine ⟨⟨d,?_⟩,Diagram.ext ea,Diagram.ext eb,Diagram.ext es⟩
  intro i j g x
  rcases h.cover i x with ⟨y,rfl⟩ | ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [ea,← a.naturality_apply,ea]; exact D.nat _ _
  · rw [eb,← b.naturality_apply,eb]; exact F.nat _ _
  · rw [es,← s.naturality_apply,es]; exact T.nat _ _


theorem cylinder : Cover (a ▷ Δ[1]) (b ▷ Δ[1]) (s ▷ Δ[1]) (u ▷ Δ[1]) (l ▷ Δ[1]) (m ▷ Δ[1]) := by
  have := h.ia
  have := h.ib
  have := h.is
  refine ⟨monoCylinder _,monoCylinder _,monoCylinder _,?_,?_,?_,?_⟩
  · rintro i ⟨x,t⟩
    rcases h.cover i x with ⟨y,rfl⟩ | ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact .inl ⟨(y,t),rfl⟩
    · exact .inr (.inl ⟨(y,t),rfl⟩)
    · exact .inr (.inr ⟨(y,t),rfl⟩)
  · intro i y z e
    exact h.disj i y.1 z.1 (congrArg (fun x : (X ⊗ Δ[1]).obj i => x.1) e)
  · rintro i ⟨y,t⟩ ⟨z,w⟩ e
    obtain ⟨d,rfl,rfl⟩ := h.left i y z (congrArg (fun x : (X ⊗ Δ[1]).obj i => x.1) e)
    exact ⟨(d,t),rfl,Prod.ext rfl (congrArg (fun x : (X ⊗ Δ[1]).obj i => x.2) e)⟩
  · rintro i ⟨y,t⟩ ⟨z,w⟩ e
    obtain ⟨d,rfl,rfl⟩ := h.right i y z (congrArg (fun x : (X ⊗ Δ[1]).obj i => x.1) e)
    exact ⟨(d,t),rfl,Prod.ext rfl (congrArg (fun x : (X ⊗ Δ[1]).obj i => x.2) e)⟩
end Cover


structure Rim (u : A ⟶ B) where
  space : Base
  inc : space ⟶ B ⊗ Δ[1]
  mono : Mono inc
  low : B ⟶ space
  high : B ⟶ space
  side : A ⊗ Δ[1] ⟶ space
  lo : low ≫ inc = ι₀
  hi : high ≫ inc = ι₁
  si : side ≫ inc = u ▷ Δ[1]
  cover : Cover low high side u ι₀ ι₁

namespace Rim
variable {u : A ⟶ B}

def make (u : A ⟶ B) [Mono u] : Rim u := by
  let S : (B ⊗ Δ[1]).Subcomplex :=
    Subcomplex.range ι₀ ⊔ (Subcomplex.range ι₁ ⊔ Subcomplex.range (u ▷ Δ[1]))
  let a : B ⟶ (S : Base) := Subfunctor.lift ι₀ le_sup_left
  let b : B ⟶ (S : Base) := Subfunctor.lift ι₁ (le_sup_left.trans le_sup_right)
  let s : A ⊗ Δ[1] ⟶ (S : Base) := Subfunctor.lift (u ▷ Δ[1]) (le_sup_right.trans le_sup_right)
  have ha : a ≫ S.ι = ι₀ := rfl
  have hb : b ≫ S.ι = ι₁ := rfl
  have hs : s ≫ S.ι = u ▷ Δ[1] := rfl
  have : Mono (ι₀ : B ⟶ _) := mono_of_mono_fac (ι₀_fst B)
  have : Mono (ι₁ : B ⟶ _) := mono_of_mono_fac (ι₁_fst B)
  have := monoCylinder u
  refine ⟨S,S.ι,inferInstance,a,b,s,ha,hb,hs,mono_of_mono_fac ha,mono_of_mono_fac hb,
    mono_of_mono_fac hs,?_,?_,?_,?_⟩
  · rintro i ⟨x,hx⟩
    rcases hx with ⟨y,rfl⟩ | ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact .inl ⟨y,rfl⟩
    · exact .inr (.inl ⟨y,rfl⟩)
    · exact .inr (.inr ⟨y,rfl⟩)
  · intro i x y e
    have eq := congrArg (fun z : (S : Base).obj i => stdSimplex.asOrderHom z.val.2 0) e
    exact (show (0 : Fin 2) ≠ 1 by decide) eq
  · rintro i x ⟨y,t⟩ e
    refine ⟨y,(congrArg (fun z : (S : Base).obj i => z.val.1) e).symm,?_⟩
    apply Prod.ext
    · rfl
    · exact congrArg (fun z : (S : Base).obj i => z.val.2) e
  · rintro i x ⟨y,t⟩ e
    refine ⟨y,(congrArg (fun z : (S : Base).obj i => z.val.1) e).symm,?_⟩
    apply Prod.ext
    · rfl
    · exact congrArg (fun z : (S : Base).obj i => z.val.2) e

variable (R : Rim u)
include R

lemma vertices (v : Δ[0] ⟶ R.space) :
    (∃ a : Δ[0] ⟶ B, v = a ≫ R.low) ∨ (∃ a : Δ[0] ⟶ B, v = a ≫ R.high) := by
  let z := yonedaEquiv (v ≫ R.inc)
  have := R.mono
  let a : Δ[0] ⟶ B := yonedaEquiv.symm z.1
  have e : z.2 0 = 0 ∨ z.2 0 = 1 := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) _
  rcases e with e | e
  · left; refine ⟨a,?_⟩
    rw [← cancel_mono R.inc,Category.assoc,R.lo]
    apply SSet.yonedaEquiv.injective
    apply Prod.ext
    · exact (SSet.yonedaEquiv.apply_symm_apply z.1).symm
    · apply SSet.stdSimplex.ext
      intro k
      fin_cases k
      exact e
  · right; refine ⟨a,?_⟩
    rw [← cancel_mono R.inc,Category.assoc,R.hi]
    apply SSet.yonedaEquiv.injective
    apply Prod.ext
    · exact (SSet.yonedaEquiv.apply_symm_apply z.1).symm
    · apply SSet.stdSimplex.ext
      intro k
      fin_cases k
      exact e

lemma fill (hπ : Universal π) (P Q : Diagram π B) (T : Diagram π (A ⊗ Δ[1]))
    (hp : P.Good) (hq : Q.Good) (l : P.res u = T.res ι₀) (m : Q.res u = T.res ι₁)
    (g : B ⊗ Δ[1] ⟶ Ordered.BG r) (p : ι₀ ≫ g = P.dst) (q : ι₁ ≫ g = Q.dst)
    (s : u ▷ Δ[1] ≫ g = T.dst) :
    ∃ W : Diagram π (B ⊗ Δ[1]), W.res ι₀ = P ∧ W.res ι₁ = Q ∧ W.res (u ▷ Δ[1]) = T ∧ W.dst = g := by
  obtain ⟨D,h₀,h₁,hs⟩ := R.cover.glue P Q T l m
  have hd : D.Good := by
    rw [Diagram.good_iff]
    intro v
    rcases R.vertices v with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [← Diagram.res_res,h₀]
      exact (Diagram.good_iff P).mp hp a
    · rw [← Diagram.res_res,h₁]
      exact (Diagram.good_iff Q).mp hq a
  have w : R.inc ≫ g = D.dst := by
    apply R.cover.hom_ext
    · rw [← Category.assoc,R.lo,p,← h₀,Diagram.dst_res]
    · rw [← Category.assoc,R.hi,q,← h₁,Diagram.dst_res]
    · rw [← Category.assoc,R.si,s,← hs,Diagram.dst_res]
  have := R.mono
  obtain ⟨W,k,e⟩ := Diagram.fill hπ R.inc D hd g w
  refine ⟨W,?_,?_,?_,e⟩
  · rw [← R.lo,← Diagram.res_res,k,h₀]
  · rw [← R.hi,← Diagram.res_res,k,h₁]
  · rw [← R.si,← Diagram.res_res,k,hs]

end Rim


namespace Diagram
variable {u : A ⟶ B} {P : Track f g} {t : Comp π P.map}

def pack (P : Track f g) (t : Comp π P.map) (ht : Transport P t) : Diagram π (B ⊗ Δ[1]) :=
  ofHom t ht.1.choose

lemma pack_top (ht : Transport P t) : (pack P t ht).res ι₁ = identity π g := by
  unfold pack identity
  exact ofHom_res P.finish (by rw [← Category.assoc,ι₁_fst,Category.id_comp]) ht.2

lemma pack_bottom (ht : Transport P t) :
    (pack P t ht).res ι₀ = ofHom (bottom P t) (comparisonBottom P ht).choose := by
  unfold pack
  exact ofHom_res P.start (by rw [← Category.assoc,ι₀_fst,Category.id_comp]) rfl

lemma pack_good (ht : Transport P t) : (pack P t ht).Good := good_ofHom ht.1

lemma realize (D : Diagram π (B ⊗ Δ[1])) (hπ : Universal π) (e : Comp π f)
    (he : IsComparison e g)
    (l : D.res ι₀ = ofHom e he.choose) (k : D.res ι₁ = identity π g)
    (d : D.dst = fst _ _ ≫ g) :
    ∃ (P : Track f g) (t : Comp π P.map) (ht : Transport P t),
      bottom P t = e ∧ pack P t ht = D := by
  have h₀ : ι₀ ≫ D.src = f := congrArg src l
  have h₁ : ι₁ ≫ D.src = g := congrArg src k
  let P : Track f g := ⟨D.src,h₀,h₁⟩
  have h : Transport P D.hom :=
    transportOfTop hπ.1 P D.hom (by rw [D.over,d])
      ((res_eq D ι₁ h₁ (congrArg dst k) _ pullback.condition.symm).mp k)
  refine ⟨P,D.hom,h,(res_eq D ι₀ h₀ (congrArg dst l) _ he.choose).mp l,?_⟩
  have aux (g : B ⊗ Δ[1] ⟶ Ordered.BG r) (e : D.dst = g)
      (w : D.hom ≫ π = pullback.fst D.src π ≫ g) : ofHom D.hom w = D := by
    subst g; exact eq_ofHom D
  exact aux _ d h.1.choose

lemma pathFill (hπ : Universal π) (u : A ⟶ B) [Mono u] (e : Comp π f)
    (he : IsComparison e g) (T : Diagram π (A ⊗ Δ[1]))
    (l : (ofHom e he.choose).res u = T.res ι₀)
    (k : (identity π g).res u = T.res ι₁)
    (d : u ▷ Δ[1] ≫ fst _ _ ≫ g = T.dst) :
    ∃ (P : Track f g) (t : Comp π P.map) (ht : Transport P t),
      bottom P t = e ∧ (pack P t ht).res (u ▷ Δ[1]) = T := by
  obtain ⟨D,h₀,h₁,h,w⟩ := (Rim.make u).fill hπ (ofHom e he.choose) (identity π g)
    T (good_ofHom he) (identity_good _ _) l k (fst _ _ ≫ g)
    (by rw [← Category.assoc,ι₀_fst,Category.id_comp]; rfl)
    (by rw [← Category.assoc,ι₁_fst,Category.id_comp]; rfl) d
  obtain ⟨P,t,ht,b,c⟩ := realize D hπ e he h₀ h₁ w
  exact ⟨P,t,ht,b,by rw [c,h]⟩

end Diagram

open Diagram in
theorem paths : Paths := by
  intro r E π hπ B f g e he
  constructor
  · let u := (⊥ : B.Subcomplex).ι
    let T := (identity π g).res (fst _ (Δ[1] : Base) ≫ u)
    have l : (ofHom e he.choose).res u = T.res ι₀ :=
      Diagram.ext fun _ x => False.elim x.property
    have k : (identity π g).res u = T.res ι₁ :=
      Diagram.ext fun _ x => False.elim x.property
    obtain ⟨P,t,ht,b,_⟩ := pathFill hπ u e he T l k (by
      unfold T
      rw [dst_res,whiskerRight_fst_assoc,Category.assoc]; rfl)
    exact ⟨P,t,ht,b⟩
  · intro A u mu R a ha w
    have l : (ofHom e he.choose).res u = (pack R a ha).res ι₀ := by
      rw [pack_bottom]
      exact ofHom_res rfl rfl w.symm
    obtain ⟨P,t,ht,b,k⟩ := pathFill hπ u e he (pack R a ha) l
      (by rw [pack_top,identity_res]) (by rw [whiskerRight_fst_assoc]; rfl)
    have h : u ▷ Δ[1] ≫ P.map = R.map := congrArg src k
    refine ⟨P,t,ht,b,h,?_⟩
    have H := (res_eq (pack P t ht) (u ▷ Δ[1]) h (congrArg dst k) a ha.1.choose).mp k
    unfold pack at H
    rw [ofHom_hom] at H
    exact H


namespace Diagram
variable {e d : Comp π f} {u : A ⟶ B}

lemma fromRel (he : IsComparison e g) (hd : IsComparison d g)
    (h : Rel e d g (incl π u rfl)) :
    ∃ H : Diagram π (B ⊗ Δ[1]), H.src = fst _ _ ≫ f ∧ H.dst = fst _ _ ≫ g ∧
      H.res ι₀ = ofHom e he.choose ∧ H.res ι₁ = ofHom d hd.choose ∧
      H.res (u ▷ Δ[1]) = (ofHom e he.choose).res (fst _ _ ≫ u) := by
  obtain ⟨K,k₀,k₁,w,l⟩ := h
  let p : B ⊗ Δ[1] ⟶ B := fst _ _
  let t : pullback (p ≫ f) π ⟶ pullback f π ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (incl π p rfl) (pullback.fst _ _ ≫ snd _ _)
  have wt : (t ≫ K) ≫ π = pullback.fst (p ≫ f) π ≫ p ≫ g := by
    rw [Category.assoc,w]
    simp [t,incl]
  have h₀ : ι₀ ≫ p ≫ f = f := by unfold p; rw [← Category.assoc,ι₀_fst,Category.id_comp]
  have h₁ : ι₁ ≫ p ≫ f = f := by unfold p; rw [← Category.assoc,ι₁_fst,Category.id_comp]
  have h₀' : incl π ι₀ h₀ ≫ t = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [ι₀_fst]
      apply pullback.hom_ext <;> simp [t,incl,p]
    · simp [t,incl]
  have h₁' : incl π ι₁ h₁ ≫ t = ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [ι₁_fst]
      apply pullback.hom_ext <;> simp [t,incl,p]
    · simp [t,incl]
  refine ⟨ofHom (t ≫ K) wt,rfl,rfl,
    ofHom_res h₀ (by unfold p; simp) (by rw [← Category.assoc,h₀',k₀]),
    ofHom_res h₁ (by unfold p; simp) (by rw [← Category.assoc,h₁',k₁]),?_⟩
  let v := fst A (Δ[1] : Base) ≫ u
  have a : u ▷ Δ[1] ≫ p ≫ f = v ≫ f := by simp [v,p]
  have b : u ▷ Δ[1] ≫ p ≫ g = v ≫ g := by simp [v,p]
  let j := incl π u (rfl : u ≫ f = u ≫ f)
  let S : pullback (v ≫ f) π ⟶ pullback (u ≫ f) π ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift
      (incl π (fst A (Δ[1] : Base)) (Category.assoc _ _ _).symm)
      (pullback.fst _ _ ≫ snd _ _)
  have sj : S ≫ fst _ _ ≫ j = incl π v rfl := by
    apply pullback.hom_ext <;> simp [S,v,j,incl]
  have eq : incl π (u ▷ Δ[1]) a ≫ t = S ≫ j ▷ Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc (incl _ _ a) t,Category.assoc S,whiskerRight_fst,sj]
      apply pullback.hom_ext <;> simp [v,t,incl,p]
    · simp [S,t,incl]
  have w' : (incl π v (rfl : v ≫ f = v ≫ f) ≫ e) ≫ π = pullback.fst _ _ ≫ v ≫ g := by
    simp [incl,he.choose]
  apply (ofHom_res (w := wt) (v := w') a b ?_).trans
  · exact (ofHom_res rfl rfl rfl).symm
  · rw [← Category.assoc,eq,Category.assoc S,show j ▷ Δ[1] ≫ K = fst _ _ ≫ j ≫ e from l,
      ← Category.assoc (fst _ _),← Category.assoc,sj]


lemma asHom (D : Diagram π B) (s : D.src = f) (t : D.dst = g) :
    ∃ (e : Comp π f) (w : e ≫ π = pullback.fst f π ≫ g), D = ofHom e w := by
  subst f g
  exact ⟨_,_,(eq_ofHom D).symm⟩

lemma toRel (he : IsComparison e g) (hd : IsComparison d g)
    (H : Diagram π (B ⊗ Δ[1])) (s : H.src = fst _ _ ≫ f) (t : H.dst = fst _ _ ≫ g)
    (l : H.res ι₀ = ofHom e he.choose) (k : H.res ι₁ = ofHom d hd.choose)
    (h : H.res (u ▷ Δ[1]) = (ofHom e he.choose).res (fst _ _ ≫ u)) :
    Rel e d g (incl π u rfl) := by
  obtain ⟨K,w,rfl⟩ := H.asHom s t
  let v := fst A (Δ[1] : Base) ≫ u
  let p := fst B (Δ[1] : Base)
  have h₀ : ι₀ ≫ p ≫ f = f := by simp [p]
  have h₁ : ι₁ ≫ p ≫ f = f := by simp [p]
  have a : u ▷ Δ[1] ≫ p ≫ f = v ≫ f := by simp [v,p]
  have b : u ▷ Δ[1] ≫ p ≫ g = v ≫ g := by simp [v,p]
  have w' : (incl π v (rfl : v ≫ f = v ≫ f) ≫ e) ≫ π = pullback.fst _ _ ≫ v ≫ g := by
    simp [incl,he.choose]
  have E₀ := (res_eq (ofHom K w) ι₀ h₀ (congrArg dst l) _ he.choose).mp l
  have E₁ := (res_eq (ofHom K w) ι₁ h₁ (congrArg dst k) _ hd.choose).mp k
  have Es := (res_eq (ofHom K w) (u ▷ Δ[1]) a b _ w').mp (h.trans (ofHom_res rfl rfl rfl))
  rw [ofHom_hom] at E₀ E₁ Es
  let L := pullback.lift (f := p ≫ f) (g := π) (pullback.fst f π ▷ Δ[1])
    (fst _ _ ≫ pullback.snd f π) (by simp [p,pullback.condition])
  have L₀ : ι₀ ≫ L = incl π ι₀ h₀ := by
    apply pullback.hom_ext <;> simp [L,incl]
  have L₁ : ι₁ ≫ L = incl π ι₁ h₁ := by
    apply pullback.hom_ext <;> simp [L,incl]
  let j := incl π u (rfl : u ≫ f = u ≫ f)
  let M := pullback.lift (f := v ≫ f) (g := π) (pullback.fst (u ≫ f) π ▷ Δ[1])
    (fst _ _ ≫ pullback.snd (u ≫ f) π) (by simp [v,pullback.condition])
  have Ls : j ▷ Δ[1] ≫ L = M ≫ incl π _ a := by
    apply pullback.hom_ext
    · simp [L,M,incl,j,← comp_whiskerRight]
    · simp [L,M,incl,j]
  refine ⟨L ≫ K,by rw [← Category.assoc,L₀,E₀],by rw [← Category.assoc,L₁,E₁],?_,?_⟩
  · rw [Category.assoc,w]
    simp [L,p]
  · change j ▷ Δ[1] ≫ L ≫ K = fst _ _ ≫ j ≫ e
    rw [← Category.assoc,Ls,Category.assoc M,Es,← Category.assoc M]
    have H : M ≫ incl π v rfl = fst _ _ ≫ j := by
      apply pullback.hom_ext <;> simp [M,v,j,incl]
    rw [H,Category.assoc]

end Diagram


section SquaresProof
open Diagram
variable {u : A ⟶ B} {P Q : Track f g} {t : Comp π P.map} {d : Comp π Q.map}

lemma squareOfRel (hπ : Universal π) [Mono u]
    (ht : Transport P t) (hd : Transport Q d)
    (hs : (pack P t ht).res (u ▷ Δ[1]) = (pack Q d hd).res (u ▷ Δ[1]))
    (h : Rel (bottom P t) (bottom Q d) g (incl π u rfl)) :
    Square P Q u := by
  let R := Rim.make u
  let D := pack P t ht
  let F := pack Q d hd
  let L := ofHom (bottom P t) (comparisonBottom P ht).choose
  let J := ofHom (bottom Q d) (comparisonBottom Q hd).choose
  have dl : D.res ι₀ = L := pack_bottom ht
  have fl : F.res ι₀ = J := pack_bottom hd
  have dh : D.res ι₁ = identity π g := pack_top ht
  have fh : F.res ι₁ = identity π g := pack_top hd
  obtain ⟨H,hf,hg,h₀,h₁,hR⟩ := fromRel (comparisonBottom P ht) (comparisonBottom Q hd) h
  let K := (identity π g).res (fst B (Δ[1] : Base))
  let S := (D.res (u ▷ Δ[1])).res (fst _ (Δ[1] : Base))
  have hl : H.res (u ▷ Δ[1]) = S.res ((ι₀ : A ⟶ _) ▷ Δ[1]) := by
    change H.res _ = L.res _ at hR
    unfold S
    rw [hR,res_res,whiskerRight_fst,← dl,res_res,res_res,Category.assoc,Category.assoc,ι₀_comp]
  have hk : K.res (u ▷ Δ[1]) = S.res ((ι₁ : A ⟶ _) ▷ Δ[1]) := by
    unfold K S
    rw [res_res,res_res,whiskerRight_fst,whiskerRight_fst,← dh,res_res,res_res,
      Category.assoc,Category.assoc,ι₁_comp]
  obtain ⟨T,l,k,s⟩ := R.cover.cylinder.glue H K S hl hk
  have l₀ : D.res R.inc = T.res ι₀ := by
    apply R.cover.ext
    · rw [res_res,R.lo,dl,res_res,← ι₀_comp,← res_res,l,h₀]
    · rw [res_res,R.hi,dh,res_res,← ι₀_comp,← res_res,k]
      unfold K
      rw [res_res,ι₀_fst]; rfl
    · rw [res_res,R.si,res_res,← ι₀_comp,← res_res,s]
      unfold S
      rw [res_res,ι₀_fst]; rfl
  have l₁ : F.res R.inc = T.res ι₁ := by
    apply R.cover.ext
    · rw [res_res,R.lo,fl,res_res,← ι₁_comp,← res_res,l,h₁]
    · rw [res_res,R.hi,fh,res_res,← ι₁_comp,← res_res,k]
      unfold K
      rw [res_res,ι₁_fst]; rfl
    · rw [res_res,R.si,res_res,← ι₁_comp,← res_res,s]
      unfold S
      rw [res_res,ι₁_fst]
      exact hs.symm
  let G := fst (B ⊗ Δ[1]) (Δ[1] : Base) ≫ fst B (Δ[1] : Base) ≫ g
  have wt : R.inc ▷ Δ[1] ≫ G = T.dst := by
    apply R.cover.cylinder.hom_ext
    · rw [← Category.assoc,← comp_whiskerRight,R.lo,← dst_res,l,hg]
      simp [G]
    · rw [← Category.assoc,← comp_whiskerRight,R.hi,← dst_res,k]
      change _ = fst _ _ ≫ g
      simp [G]
    · rw [← Category.assoc,← comp_whiskerRight,R.si,← dst_res,s]
      change _ = fst _ _ ≫ u ▷ Δ[1] ≫ fst _ _ ≫ g
      simp [G]
  have := R.mono
  obtain ⟨W,w₀,w₁,w,_⟩ := (Rim.make R.inc).fill hπ D F T (pack_good ht) (pack_good hd)
    l₀ l₁ G (by simp [G]; rfl) (by simp [G]; rfl) wt
  have face {Z : Base} (i : Z ⟶ R.space) :
      W.res ((i ≫ R.inc) ▷ Δ[1]) = T.res (i ▷ Δ[1]) := by
    rw [comp_whiskerRight,← res_res,w]
  have a := face R.low
  have b := face R.high
  have c := face R.side
  rw [R.lo,l] at a
  rw [R.hi,k] at b
  rw [R.si,s] at c
  exact ⟨W.src,congrArg src w₀,congrArg src w₁,(congrArg src a).trans hf,
    congrArg src b,congrArg src c⟩


def flipSquare (B : Base) : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun x => ((x.1.1,x.2),x.1.2)
  naturality _ _ _ := rfl

private lemma flip_low (B : Base) : ι₀ ≫ flipSquare B = (ι₀ : B ⟶ _) ▷ Δ[1] := rfl
private lemma flip_high (B : Base) : ι₁ ≫ flipSquare B = (ι₁ : B ⟶ _) ▷ Δ[1] := rfl
private lemma low_flip (B : Base) : (ι₀ : B ⟶ _) ▷ Δ[1] ≫ flipSquare B = ι₀ := rfl
private lemma high_flip (B : Base) : (ι₁ : B ⟶ _) ▷ Δ[1] ≫ flipSquare B = ι₁ := rfl
private lemma flip_nat (u : A ⟶ B) :
    (u ▷ Δ[1]) ▷ Δ[1] ≫ flipSquare B = flipSquare A ≫ (u ▷ Δ[1]) ▷ Δ[1] := rfl
private lemma flip_proj (A : Base) :
    flipSquare A ≫ fst _ _ = fst A (Δ[1] : Base) ▷ Δ[1] := rfl

lemma relOfSquare (hπ : Universal π) [Mono u]
    (ht : Transport P t) (hd : Transport Q d)
    (hs : (pack P t ht).res (u ▷ Δ[1]) = (pack Q d hd).res (u ▷ Δ[1]))
    (h : Square P Q u) :
    Rel (bottom P t) (bottom Q d) g (incl π u rfl) := by
  let R := Rim.make u
  let D := pack P t ht
  let F := pack Q d hd
  let S := (D.res (u ▷ Δ[1])).res (fst A (Δ[1] : Base) ▷ Δ[1])
  have hl : D.res (u ▷ Δ[1]) = S.res ((ι₀ : A ⟶ _) ▷ Δ[1]) := by
    unfold S
    rw [res_res,← comp_whiskerRight,ι₀_fst,id_whiskerRight]; rfl
  have hk : F.res (u ▷ Δ[1]) = S.res ((ι₁ : A ⟶ _) ▷ Δ[1]) := by
    unfold S
    rw [res_res,← comp_whiskerRight,ι₁_fst,id_whiskerRight]
    exact hs.symm
  obtain ⟨T,l,k,s⟩ := R.cover.cylinder.glue D F S hl hk
  obtain ⟨H,h₀,h₁,hf,hg,hR⟩ := h
  let V : Track (fst B (Δ[1] : Base) ≫ f) (fst B (Δ[1] : Base) ≫ g) :=
    ⟨flipSquare B ≫ H,by rw [← Category.assoc,flip_low,hf],
      by rw [← Category.assoc,flip_high,hg]⟩
  have ts : T.src = (V.restrict R.inc).map := by
    apply R.cover.cylinder.hom_ext
    · change _ = _ ≫ R.inc ▷ Δ[1] ≫ flipSquare B ≫ H
      rw [← src_res,l,← Category.assoc,← comp_whiskerRight,R.lo,← Category.assoc,low_flip,h₀]
      rfl
    · change _ = _ ≫ R.inc ▷ Δ[1] ≫ flipSquare B ≫ H
      rw [← src_res,k,← Category.assoc,← comp_whiskerRight,R.hi,← Category.assoc,high_flip,h₁]
      rfl
    · change _ = _ ≫ R.inc ▷ Δ[1] ≫ flipSquare B ≫ H
      rw [← src_res,s,← Category.assoc,← comp_whiskerRight,R.si,← Category.assoc,flip_nat,
        Category.assoc,hR,← Category.assoc,flip_proj]
      rfl
  have td : T.dst = fst _ _ ≫ R.inc ≫ fst _ _ ≫ g := by
    apply R.cover.cylinder.hom_ext
    · rw [← dst_res,l,whiskerRight_fst_assoc,← Category.assoc R.low,R.lo,
        ← Category.assoc ι₀,ι₀_fst,Category.id_comp]; rfl
    · rw [← dst_res,k,whiskerRight_fst_assoc,← Category.assoc R.high,R.hi,
        ← Category.assoc ι₁,ι₁_fst,Category.id_comp]; rfl
    · rw [← dst_res,s,whiskerRight_fst_assoc,← Category.assoc R.side,R.si,whiskerRight_fst_assoc]
      change (fst A (Δ[1] : Base) ▷ Δ[1]) ≫ u ▷ Δ[1] ≫ fst _ _ ≫ g = _
      simp
  have top : T.res ι₁ = identity π (R.inc ≫ fst _ _ ≫ g) := by
    apply R.cover.ext
    · rw [res_res,← ι₁_comp,← res_res,l,identity_res,← Category.assoc R.low,R.lo,
        ← Category.assoc ι₀,ι₀_fst,Category.id_comp]
      exact pack_top ht
    · rw [res_res,← ι₁_comp,← res_res,k,identity_res,← Category.assoc R.high,R.hi,
        ← Category.assoc ι₁,ι₁_fst,Category.id_comp]
      exact pack_top hd
    · rw [res_res,← ι₁_comp,← res_res,s,identity_res,← Category.assoc R.side,R.si,
        whiskerRight_fst_assoc]
      unfold S
      rw [res_res,ι₁_comp,res_res,Category.assoc,ι₁_comp,← Category.assoc,← res_res]
      have a : D.res ι₁ = identity π g := pack_top ht
      rw [a,identity_res,Category.assoc]
  obtain ⟨a,wa,ea⟩ := T.asHom ts td
  have ta : Transport (V.restrict R.inc) a := by
    apply transportOfTop hπ.1 _ _ wa
    rw [ea] at top
    have e := (res_eq (ofHom a wa) ι₁ (V.restrict R.inc).finish
      (congrArg dst top) _ pullback.condition.symm).mp top
    rw [ofHom_hom] at e
    exact e
  have := R.mono
  obtain ⟨v,hv,ev⟩ := relativeTransport hπ.1 V R.inc a ta
  let W := pack V v hv
  have we : W.res (R.inc ▷ Δ[1]) = T := by
    rw [ea]
    exact ofHom_res rfl (whiskerRight_fst_assoc _ _ _) ev
  have edge {Z : Base} (i : Z ⟶ R.space) :
      W.res ((i ≫ R.inc) ▷ Δ[1]) = T.res (i ▷ Δ[1]) := by
    rw [comp_whiskerRight,← res_res,we]
  have a₀ := edge R.low
  have a₁ := edge R.high
  have a₂ := edge R.side
  rw [R.lo,l] at a₀
  rw [R.hi,k] at a₁
  rw [R.si,s] at a₂
  apply toRel (comparisonBottom P ht) (comparisonBottom Q hd) (W.res ι₀)
  · exact V.start
  · rw [dst_res]
    change ι₀ ≫ fst _ _ ≫ fst _ _ ≫ g = _
    rw [← Category.assoc,ι₀_fst,Category.id_comp]
  · rw [res_res,← ι₀_comp,← res_res,a₀]
    exact pack_bottom ht
  · rw [res_res,← ι₀_comp,← res_res,a₁]
    exact pack_bottom hd
  · rw [res_res,← ι₀_comp,← res_res,a₂]
    have eq : D.res ι₀ = ofHom (bottom P t) (comparisonBottom P ht).choose := pack_bottom ht
    unfold S
    rw [res_res,ι₀_comp,res_res,Category.assoc,ι₀_comp,← Category.assoc,← res_res,eq]


end SquaresProof

open Diagram in
theorem squares : Squares := by
  intro r E π hπ B f g P Q t d ht hd A u mu h w
  have eq : (pack P t ht).res (u ▷ Δ[1]) = (pack Q d hd).res (u ▷ Δ[1]) := by
    let v := u ▷ Δ[1]
    have x : restrictComp t v ≫ π =
        pullback.fst (v ≫ P.map) π ≫ v ≫ fst _ _ ≫ g := by
      simp [restrictComp,incl,ht.1.choose]
    unfold pack
    exact (ofHom_res (u := v) (v := x) rfl rfl rfl).trans
      (ofHom_res (v := x) h rfl w).symm
  exact ⟨relOfSquare hπ ht hd eq,squareOfRel hπ ht hd eq⟩

end IndexGeometry.TOP08.FamilyExtension

