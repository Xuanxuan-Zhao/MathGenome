import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalInverse
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IntervalNerve
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideComposition
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operadic
open Specs.JointFoundations.FND08.WideComposition
open private ends pairEnds from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
namespace JointFoundations.FND08.IntervalInverse
open WideKan WideComposition
noncomputable section
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {X Y Z T : SSet.{u}} {x y z : X _⦋0⦌}

def tips : ends Δ[0] ⟶ (Δ[1] : SSet.{u}) :=
  pairEnds (stdSimplex.δ 1) (stdSimplex.δ 0)

instance : Mono tips.{u} := by
  unfold tips
  rw [stdSimplex.δ_one_eq_const,stdSimplex.δ_zero_eq_const]
  apply (NatTrans.mono_iff_mono_app _).mpr
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).mpr
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (by ext j; have e : a j = b j := (Fin.eq_zero _).trans (Fin.eq_zero _).symm; exact congrArg Fin.val e)
  · have e : (0 : Fin 2) = 1 := congrArg (fun t => t 0) h
    contradiction
  · have e : (1 : Fin 2) = 0 := congrArg (fun t => t 0) h
    contradiction
  · exact congrArg Sum.inr (by ext j; have e : a j = b j := (Fin.eq_zero _).trans (Fin.eq_zero _).symm; exact congrArg Fin.val e)

abbrev E := Subcomplex.range tips.{u}

def rowsMap (x y : X _⦋0⦌) : E.toSSet ⟶ X :=
  inv (Subcomplex.toRange tips) ≫ pairEnds (SSet.const x) (SSet.const y)

lemma rowCriterion (d : T ⊗ Δ[1] ⟶ X) :
    T ◁ E.ι ≫ d = snd _ _ ≫ rowsMap x y ↔
      ι₀ ≫ d = SSet.const x ∧ ι₁ ≫ d = SSet.const y := by
  rw [← cancel_epi (T ◁ Subcomplex.toRange tips), ← whiskerLeft_comp_assoc,
    Subcomplex.toRange_ι, ← Category.assoc _ (snd _ _) _, whiskerLeft_snd,
    Category.assoc, rowsMap, IsIso.hom_inv_id_assoc]
  rw [tips,stdSimplex.δ_one_eq_const,stdSimplex.δ_zero_eq_const]
  constructor
  · intro h
    constructor <;> ext i s
    · exact congr($(h).app i (s,Sum.inl (stdSimplex.objEquiv.symm (SimplexCategory.const i.unop ⦋0⦌ 0))))
    · exact congr($(h).app i (s,Sum.inr (stdSimplex.objEquiv.symm (SimplexCategory.const i.unop ⦋0⦌ 0))))
  · rintro ⟨l,r⟩
    ext i p
    rcases p with ⟨s,t|t⟩
    · exact congr($(l).app i s)
    · exact congr($(r).app i s)

open Subcomplex.unionProd in
lemma prism (q : X ⟶ Y) (hq : IsTrivialKanFibration q) (A : T.Subcomplex)
    (d : A.toSSet ⊗ Δ[1] ⟶ X) (g : T ⊗ Δ[1] ⟶ Y)
    (hd : ι₀ ≫ d = SSet.const x ∧ ι₁ ≫ d = SSet.const y)
    (hg : ι₀ ≫ g = SSet.const (q.app _ x) ∧ ι₁ ≫ g = SSet.const (q.app _ y))
    (w : d ≫ q = A.ι ▷ Δ[1] ≫ g) :
    ∃ f : T ⊗ Δ[1] ⟶ X, A.ι ▷ Δ[1] ≫ f = d ∧ f ≫ q = g ∧
      ι₀ ≫ f = SSet.const x ∧ ι₁ ≫ f = SSet.const y := by
  let P := Subcomplex.unionProd.isPushout A E
  have h : A.ι ▷ E.toSSet ≫ snd _ _ ≫ rowsMap x y = A.toSSet ◁ E.ι ≫ d := by
    rw [(rowCriterion d).mpr hd]
    simp
  have k : rowsMap x y ≫ q = rowsMap (q.app _ x) (q.app _ y) := by
    simp only [rowsMap, Category.assoc]
    congr 1
    ext i t
    rcases t with t|t
    · exact congr($(SSet.const_comp (X := Δ[0]) x q).app i t)
    · exact congr($(SSet.const_comp (X := Δ[0]) y q).app i t)
  have := liftsAllMonos q hq (A.unionProd E).ι
  have sq : CommSq (P.desc _ _ h) (A.unionProd E).ι q g := by
    constructor
    apply P.hom_ext
    · rw [IsPushout.inl_desc_assoc,ι₁_ι_assoc, Category.assoc,k,(rowCriterion g).mpr hg]
    · rw [IsPushout.inr_desc_assoc,ι₂_ι_assoc,w]
  refine ⟨sq.lift,?_,sq.fac_right,(rowCriterion _).mp ?_⟩
  · rw [← ι₂_ι,Category.assoc,sq.fac_left,IsPushout.inr_desc]
  · rw [← ι₁_ι,Category.assoc,sq.fac_left,IsPushout.inl_desc]

variable (q : X ⟶ Y) (r : Y ⟶ Base) {m n : FinStar}

def relMap (x y : X _⦋0⦌) (a : m ⟶ n) :
    M (q ≫ r) x y a ⟶ M r (q.app _ x) (q.app _ y) a where
  app i := TypeCat.ofHom fun d => ⟨(WideMapPost x y q).app i d.val,d.property⟩
  naturality _ _ _ := by ext s; rfl

lemma relMap_ι (x y : X _⦋0⦌) (a : m ⟶ n) :
    relMap q r x y a ≫ (relative r _ _ a).ι =
      (relative (q ≫ r) x y a).ι ≫ WideMapPost x y q := rfl

lemma relTrivial (hq : IsTrivialKanFibration q) (x y : X _⦋0⦌) (a : m ⟶ n) :
    IsTrivialKanFibration (relMap q r x y a) := by
  intro k
  constructor
  intro f g sq
  let i := (relative (q ≫ r) x y a).ι
  let j := (relative r (q.app _ x) (q.app _ y) a).ι
  let t := yonedaEquiv g
  have w : (f ≫ i) ▷ Δ[1] ≫ ev x y ≫ q = ∂Δ[k].ι ▷ Δ[1] ≫ t.val.val := by
    change ((f ≫ relMap q r x y a) ≫ j) ▷ Δ[1] ≫ ev _ _ = _
    rw [sq.w,Category.assoc,comp_whiskerRight,Category.assoc]
    have h : g ≫ j = yonedaEquiv.symm t.val := by
      rw [← show yonedaEquiv.symm t = g from Equiv.symm_apply_apply _ _,yonedaEquiv_symm_comp]
      rfl
    rw [h,ev_simplex]
  obtain ⟨d,l,h,e⟩ := prism q hq ∂Δ[k] _ _ (endpoints (fixed (f ≫ i))) t.val.property
    (by rw [Category.assoc]; exact w)
  have hd : d ≫ q ≫ r = snd _ _ ≫ line a := by
    rw [← Category.assoc,h]
    exact t.property
  let s : (M (q ≫ r) x y a) _⦋k⦌ := ⟨⟨d,e⟩,hd⟩
  refine ⟨⟨⟨yonedaEquiv.symm s,?_,?_⟩⟩⟩
  · apply (cancel_mono i).mp
    apply ev_injective
    rw [Category.assoc,yonedaEquiv_symm_comp,comp_whiskerRight,Category.assoc,ev_simplex]
    exact l
  · rw [yonedaEquiv_symm_comp]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Subtype.ext h)

lemma sandwich {f g : X ⟶ Y} (h : SimpliciallyHomotopic f g) (a : T ⟶ X) (b : Y ⟶ Z) :
    SimpliciallyHomotopic (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  induction h with
  | rel f g e =>
    obtain ⟨H⟩ := e
    exact .rel _ _ ⟨{
      h := a ▷ Δ[1] ≫ H.h ≫ b
      h₀ := by rw [ι₀_comp_assoc,← Category.assoc ι₀, H.h₀]; rfl
      h₁ := by rw [ι₁_comp_assoc,← Category.assoc ι₁, H.h₁]; rfl
      rel := by ext i p; exact False.elim p.1.property }⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

lemma composeHE {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : SimplicialHomotopyEquivalence f) (k : SimplicialHomotopyEquivalence g) :
    SimplicialHomotopyEquivalence (f ≫ g) := by
  obtain ⟨a,l,r'⟩ := h
  obtain ⟨b,s,t⟩ := k
  refine ⟨b ≫ a,.trans _ _ _ ?_ l,.trans _ _ _ ?_ t⟩
  · simpa only [Category.assoc,Category.id_comp] using sandwich s f a
  · simpa only [Category.assoc,Category.id_comp] using sandwich r' b g

lemma cancelHE {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : SimplicialHomotopyEquivalence (f ≫ g)) (k : SimplicialHomotopyEquivalence g) :
    SimplicialHomotopyEquivalence f := by
  obtain ⟨a,l,r'⟩ := h
  obtain ⟨b,s,t⟩ := k
  refine ⟨g ≫ a,by simpa only [Category.assoc] using l,?_⟩
  have h₁ : SimpliciallyHomotopic ((g ≫ a) ≫ f) ((g ≫ a) ≫ f ≫ g ≫ b) := by
    simpa only [Category.assoc,Category.comp_id,Category.id_comp] using
      sandwich (.symm _ _ s) ((g ≫ a) ≫ f) (𝟙 Y)
  refine .trans _ _ _ h₁ (.trans _ _ _ ?_ s)
  simpa only [Category.assoc,Category.id_comp] using sandwich r' g b

lemma splitHE (hq : IsTrivialKanFibration q) :
    ∃ s : Y ⟶ X, s ≫ q = 𝟙 Y ∧ SimplicialHomotopyEquivalence q ∧
      SimplicialHomotopyEquivalence s := by
  obtain ⟨s,hs,H,l,k,_⟩ := sectionHomotopy q hq
  have h : SimpliciallyHomotopic (q ≫ s) (𝟙 X) :=
    .rel _ _ ⟨{ h := H, h₀ := l, h₁ := k,
                rel := by ext i p; exact False.elim p.1.property }⟩
  have e : SimpliciallyHomotopic (s ≫ q) (𝟙 Y) := by rw [hs]; exact .refl _
  exact ⟨s,hs,⟨s,h,e⟩,⟨q,e,h⟩⟩

lemma liftTri (hq : IsTrivialKanFibration q)
    (f : T ⟶ WideMap x y) (g : T ⟶ WideMap y z)
    (d : T ⟶ Tri (q.app _ x) (q.app _ y) (q.app _ z))
    (hd : d ≫ short _ _ _ = lift (f ≫ WideMapPost x y q) (g ≫ WideMapPost y z q)) :
    ∃ c : T ⟶ Tri x y z, c ≫ short _ _ _ = lift f g ∧ c ≫ post x y z q = d := by
  let a := f ▷ Δ[1] ≫ ev x y
  let b := g ▷ Δ[1] ≫ ev y z
  have w : T ◁ stdSimplex.δ (0 : Fin 2) ≫ a = T ◁ stdSimplex.δ (1 : Fin 2) ≫ b := by
    rw [stdSimplex.δ_zero_eq_const,stdSimplex.δ_one_eq_const]
    exact congrArg (fun p => fst T Δ[0] ≫ p)
      ((endpoints (fixed f)).2.trans (endpoints (fixed g)).1.symm)
  let P := WideComposition.spine T
  let u := P.desc a b w
  let v := d ▷ Δ[2] ≫ evalTri _ _ _
  have : Mono (T ◁ Λ[2,1].ι) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro i
    apply (mono_iff_injective _).mpr
    intro a b e
    have l := congrArg Prod.fst e
    have k := congrArg Prod.snd e
    exact Prod.ext l (Subtype.ext k)
  have := liftsAllMonos q hq (T ◁ Λ[2,1].ι)
  have sq : CommSq u (T ◁ Λ[2,1].ι) q v := by
    constructor
    apply P.hom_ext
    · unfold u
      rw [IsPushout.inl_desc_assoc,← whiskerLeft_comp_assoc,horn.ι_ι]
      change a ≫ q = ((d ≫ short _ _ _) ≫ fst _ _) ▷ Δ[1] ≫ ev _ _
      rw [hd,lift_fst]
      rfl
    · unfold u
      rw [IsPushout.inr_desc_assoc,← whiskerLeft_comp_assoc,horn.ι_ι]
      change b ≫ q = ((d ≫ short _ _ _) ≫ snd _ _) ▷ Δ[1] ≫ ev _ _
      rw [hd,lift_snd]
      rfl
  have l : side 2 sq.lift = a := by
    have h : T ◁ horn₂₁.ι₀₁ ≫ T ◁ Λ[2,1].ι ≫ sq.lift = a := by
      rw [sq.fac_left]; exact P.inl_desc _ _ _
    rw [← whiskerLeft_comp_assoc,horn.ι_ι] at h
    exact h
  have k : side 0 sq.lift = b := by
    have h : T ◁ horn₂₁.ι₁₂ ≫ T ◁ Λ[2,1].ι ≫ sq.lift = b := by
      rw [sq.fac_left]; exact P.inr_desc _ _ _
    rw [← whiskerLeft_comp_assoc,horn.ι_ι] at h
    exact h
  let D (i : SimplexCategoryᵒᵖ) (s : T.obj i) :=
    yonedaEquiv.symm s ▷ Δ[2] ≫ sq.lift
  have L (i : SimplexCategoryᵒᵖ) (s : T.obj i) : side 2 (D i s) = (f.app i s).val := by
    unfold D side
    rw [whisker_exchange_assoc,show T ◁ stdSimplex.δ 2 ≫ sq.lift = a from l]
    unfold a
    rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_comp,ev_simplex]
  have K (i : SimplexCategoryᵒᵖ) (s : T.obj i) : side 0 (D i s) = (g.app i s).val := by
    unfold D side
    rw [whisker_exchange_assoc,show T ◁ stdSimplex.δ 0 ≫ sq.lift = b from k]
    unfold b
    rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_comp,ev_simplex]
  have good (i : SimplexCategoryᵒᵖ) (s : T.obj i) : (tests x y z).holds i.unop (D i s) := by
    have h : (wideTests x y).holds i.unop (side 2 (D i s)) := by rw [L]; exact (f.app i s).property
    have j : (wideTests y z).holds i.unop (side 0 (D i s)) := by rw [K]; exact (g.app i s).property
    exact ⟨h,j,fixedLong _ h.1 j.2⟩
  let c : T ⟶ Tri x y z := {
    app i := TypeCat.ofHom fun s => ⟨_,good i s⟩
    naturality i j h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change D j (T.map h s) = stdSimplex.map h.unop ▷ Δ[2] ≫ D i s
      unfold D
      rw [← Category.assoc,← comp_whiskerRight,SSet.yonedaEquiv_symm_naturality_left]; rfl }
  refine ⟨c,?_,?_⟩
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro s
    exact Prod.ext (Subtype.ext (L i s)) (Subtype.ext (K i s))
  · ext i s
    apply Subtype.ext
    change D i s ≫ q = (d.app i s).val
    unfold D
    rw [Category.assoc,sq.fac_right]
    unfold v
    rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_comp,evalTri_simplex]

lemma imagePoint (e : Edge x y) :
    (WideMapPost x y q).app _ (WideComposition.pt e) = WideComposition.pt (e.map q) := by
  apply Subtype.ext
  change (WideComposition.pt e).val ≫ q = _
  rw [pt_val,pt_val,Category.assoc,yonedaEquiv_symm_comp]
  rfl

lemma relHE (hq : IsTrivialKanFibration q) (x y : X _⦋0⦌) (a : m ⟶ n) :
    SimplicialHomotopyEquivalence (relMap q r x y a) :=
  (splitHE _ (relTrivial q r hq x y a)).choose_spec.2.1

lemma forward (hq : IsTrivialKanFibration q) (e : Edge x y)
    (he : CoCartesian (q ≫ r) e) : CoCartesian r (e.map q) := by
  intro t
  obtain ⟨s,hs,_⟩ := splitHE q hq
  obtain ⟨z,rfl⟩ : ∃ z, q.app (op ⦋0⦌) z = t := ⟨s.app _ t,congr($(hs).app _ t)⟩
  intro b
  obtain ⟨f,h,⟨v,hv,rfl⟩,⟨d,l,k⟩,hh⟩ := he z b
  have eq : v = WideComposition.pt e := Subtype.ext (hv.trans (pt_val e).symm)
  subst v
  obtain ⟨a,ha,_,ea⟩ := splitHE _ (relTrivial q r hq y z b)
  let u := relMap q r x z (arrow (q ≫ r) e ≫ b)
  refine ⟨SSet.const (WideComposition.pt (e.map q)),a ≫ h ≫ u,
    ⟨_,pt_val _,rfl⟩,⟨a ≫ d ≫ post x y z q,?_,?_⟩,composeHE ea (composeHE hh (relHE q r hq _ _ _))⟩
  · rw [Category.assoc,Category.assoc,postShort,← Category.assoc d,l]
    rw [lift_map,← relMap_ι, const_comp,imagePoint,comp_lift,comp_const,← Category.assoc,ha,
      Category.id_comp]
  · rw [Category.assoc,Category.assoc,postLong,← Category.assoc d,k]
    rfl

lemma descendRel (a : m ⟶ n) (f : T ⟶ WideMap x z)
    (g : T ⟶ M r (q.app _ x) (q.app _ z) a)
    (w : f ≫ WideMapPost x z q = g ≫ (relative r _ _ a).ι) :
    ∃ h : T ⟶ M (q ≫ r) x z a, h ≫ (relative (q ≫ r) _ _ a).ι = f ∧
      h ≫ relMap q r x z a = g := by
  have l : Subcomplex.range f ≤ relative (q ≫ r) x z a := by
    rintro i _ ⟨s,rfl⟩
    have e : (f.app i s).val ≫ q = (g.app i s).val.val :=
      congrArg Subtype.val (congr($(w).app i s))
    change (f.app i s).val ≫ q ≫ r = _
    rw [← Category.assoc,e]
    exact (g.app i s).property
  refine ⟨Subcomplex.lift f l,rfl,?_⟩
  apply (cancel_mono (relative r _ _ a).ι).mp
  exact w

lemma reflectEdge (hq : IsTrivialKanFibration q) (e : Edge x y)
    (he : CoCartesian r (e.map q)) : CoCartesian (q ≫ r) e := by
  intro z b
  obtain ⟨f,h,⟨v,hv,rfl⟩,⟨d,l,k⟩,hh⟩ := he (q.app _ z) b
  have eq : v = WideComposition.pt (e.map q) := Subtype.ext (hv.trans (pt_val _).symm)
  subst v
  let a := relMap q r y z b
  let i := (relative (q ≫ r) y z b).ι
  have w : (a ≫ d) ≫ short _ _ _ =
      lift (SSet.const (WideComposition.pt e) ≫ WideMapPost x y q) (i ≫ WideMapPost y z q) := by
    rw [Category.assoc,l,comp_lift,comp_const,const_comp,imagePoint]
    rfl
  obtain ⟨c,hc,hq'⟩ := liftTri q hq _ _ _ w
  have u : (c ≫ long x y z) ≫ WideMapPost x z q =
      (a ≫ h) ≫ (relative r _ _ (arrow r (e.map q) ≫ b)).ι := by
    rw [Category.assoc,← postLong,← Category.assoc,hq',Category.assoc,k,Category.assoc]
  obtain ⟨p,hp,hpa⟩ := descendRel q r _ _ _ u
  refine ⟨_,p,⟨_,pt_val e,rfl⟩,⟨c,hc,hp.symm⟩,cancelHE ?_ (relHE q r hq x z _)⟩
  erw [hpa]
  exact composeHE (relHE q r hq y z b) hh

def endAt (X : SSet.{u}) (t : coherentIso _⦋0⦌) : X ⟶ X ⊗ coherentIso :=
  lift (𝟙 X) (SSet.const t)

lemma endMono (X : SSet.{u}) :
    Mono (pairEnds (endAt X coherentIso.x₀) (endAt X coherentIso.x₁)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).mpr
  rintro (a|a) (b|b) e
  · exact congrArg Sum.inl (congrArg Prod.fst e)
  · have h : false = true := congrArg (fun t : ComposableArrows WalkingIso.{u} n => WalkingIso.equivBool (t.obj 0)) (congrArg Prod.snd e)
    contradiction
  · have h : true = false := congrArg (fun t : ComposableArrows WalkingIso.{u} n => WalkingIso.equivBool (t.obj 0)) (congrArg Prod.snd e)
    contradiction
  · exact congrArg Sum.inr (congrArg Prod.fst e)

lemma diagram (hq : IsTrivialKanFibration q) (s : Y ⟶ X) (hs : s ≫ q = 𝟙 Y) :
    ∃ D : X ⊗ coherentIso ⟶ X, endAt X coherentIso.x₀ ≫ D = q ≫ s ∧
      endAt X coherentIso.x₁ ≫ D = 𝟙 X ∧ D ≫ q = fst _ _ ≫ q := by
  have := endMono X
  have := liftsAllMonos q hq (pairEnds (endAt X coherentIso.x₀) (endAt X coherentIso.x₁))
  have sq : CommSq (pairEnds (q ≫ s) (𝟙 X))
      (pairEnds (endAt X coherentIso.x₀) (endAt X coherentIso.x₁)) q (fst _ _ ≫ q) := by
    constructor
    ext i t
    rcases t with a|a
    · exact congr($(hs).app i (q.app i a))
    · rfl
  refine ⟨sq.lift,?_,?_,sq.fac_right⟩
  · ext i a
    exact congr($(sq.fac_left).app i (Sum.inl a))
  · ext i a
    exact congr($(sq.fac_left).app i (Sum.inr a))

lemma naturalJ [Quasicategory X] [Quasicategory Y] {F G : X ⟶ Y}
    (D : X ⊗ coherentIso ⟶ Y)
    (l : endAt X coherentIso.x₀ ≫ D = F) (k : endAt X coherentIso.x₁ ≫ D = G) :
    IsNaturalEquivalence F G (X ◁ yonedaEquiv.symm coherentIso.hom.edge ≫ D) := by
  let H := X ◁ yonedaEquiv.symm coherentIso.hom.edge ≫ D
  have h₀ : ι₀ ≫ H = F := by
    unfold H
    rw [← Category.assoc,ι₀,lift_whiskerLeft,const_comp]
    exact l
  have h₁ : ι₁ ≫ H = G := by
    unfold H
    rw [← Category.assoc,ι₁,lift_whiskerLeft,const_comp]
    exact k
  refine ⟨h₀,h₁,fun a => ?_⟩
  let m := lift (SSet.const a) (𝟙 Δ[1]) ≫ H
  have p : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.const (F.app _ a) := by
    rw [stdSimplex.δ_one_eq_const,← const_comp a F,← h₀]
    rfl
  have t : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const (G.app _ a) := by
    rw [stdSimplex.δ_zero_eq_const,← const_comp a G,← h₁]
    rfl
  obtain ⟨e,he⟩ := edgeOf m p t
  refine ⟨e,he,?_⟩
  let g := lift (SSet.const a) (𝟙 coherentIso) ≫ D
  have eq : e.edge = g.app _ coherentIso.hom.edge := by
    apply yonedaEquiv.symm.injective
    rw [he,← yonedaEquiv_symm_comp]
    rfl
  let I := coherentIso.invStructOfEqMapHom (g := g) eq
  exact ⟨edgeClass I.inv, (edgeTheory.triangle _ _ _).mp ⟨I.homInvId⟩,
    (edgeTheory.triangle _ _ _).mp ⟨I.invHomId⟩⟩

lemma inertIdentity (a : Y ⟶ Y) (ha : a = 𝟙 Y) : PreservesInert r r a := by
  subst a
  intro x y e he
  exact he

theorem general : Specs.JointFoundations.FND08.IntervalInverse.general.{u} := by
  intro X Y hX q r hq
  obtain ⟨s,hs,_⟩ := splitHE q hq
  obtain ⟨D,l,k,w⟩ := diagram q hq s hs
  refine ⟨fun x y _ _ a => ⟨_,relMap_ι q r x y a,relHE q r hq x y a⟩,
    fun e => ⟨forward q r hq e,reflectEdge q r hq e⟩,?_,s,hs,?_,?_,D,l,k,w,naturalJ D l k⟩
  · intro x y e he
    exact ⟨he.1,forward q r hq e he.2⟩
  · rw [← Category.assoc,hs,Category.id_comp]
  · intro x y e he
    have h := inertIdentity r _ hs e he
    exact ⟨h.1,reflectEdge q r hq _ h.2⟩

theorem comparison : Specs.JointFoundations.FND08.IntervalInverse.comparison.{u} := by
  obtain ⟨C,D,hC,hD,p,r,G,F,e,a,hp,hr,he,ha,hF,hG,hmap,hX,q,hq,ho,ht⟩ :=
    IntervalNerve.comparison.{u}
  refine ⟨C,D,hC,hD,p,r,G,F,e,a,hp,hr,he,ha,hF,hG,hmap,hX,q,hq,ho,ht,?_⟩
  exact @general.{u} _ _ hX q _ ht

end
end JointFoundations.FND08.IntervalInverse
