import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongOuterHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe v
namespace GeoVolumeTwo.MotExtensionStrongRestriction
open Mot MotYonedaFree MotYonedaFree.Transport
namespace Equivalences
open MotMappingCore Pointwise SSet.HomotopyCategory
variable {D : SSet.{v}}

lemma edgeGood (x : (core D : SSet) _⦋1⦌) : Good x.val := by
  have h : Good (D.map (𝟙 (op ⦋1⦌)) x.val) := x.property (𝟙 _)
  rw [D.map_id] at h
  exact h

lemma two (t : D _⦋2⦌) (h : Good (D.δ 2 t)) : Good (D.δ 1 t) ↔ Good (D.δ 0 t) := by
  let a := Edge.mk' (D.δ 2 t)
  let b := Edge.mk (D.δ 0 t) (x₀ := D.δ 0 (D.δ 2 t))
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm rfl
  let c := Edge.mk (D.δ 1 t) (x₀ := D.δ 1 (D.δ 2 t)) (x₁ := D.δ 0 (D.δ 0 t))
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).symm
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) t)
  have e : homMk a ≫ homMk b = homMk c := homMk_comp_homMk (Edge.CompStruct.mk t rfl rfl rfl)
  have : IsIso (homMk a) := h
  change Good c.edge ↔ Good b.edge
  rw [good_iff,good_iff,← e,isIso_comp_left_iff]

lemma classify : ∀ e : ⦋1⦌ ⟶ ⦋2⦌, e = SimplexCategory.δ 0 ∨ e = SimplexCategory.δ 1 ∨
    e = SimplexCategory.δ 2 ∨ ∃ j : Fin 3, e = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ j := by
  intro e
  have h := e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  generalize hx : e.toOrderHom 0 = x at h
  generalize hy : e.toOrderHom 1 = y at h
  fin_cases x <;> fin_cases y <;> first
    | solve
      | left; ext j; fin_cases j <;> first | exact congrArg Fin.val hx | exact congrArg Fin.val hy
      | right; left; ext j; fin_cases j <;> first | exact congrArg Fin.val hx | exact congrArg Fin.val hy
      | right; right; left; ext j; fin_cases j <;> first | exact congrArg Fin.val hx | exact congrArg Fin.val hy
      | right; right; right; refine ⟨e.toOrderHom 0,?_⟩; ext j; fin_cases j
        · rfl
        · exact congrArg Fin.val (hy.trans hx.symm)
      | exfalso; revert h; decide

lemma triangleMem (t : D _⦋2⦌) (a : Good (D.δ 2 t)) (b : Good (D.δ 1 t)) :
    t ∈ (core D).obj _ := by
  intro e
  rcases classify e with rfl | rfl | rfl | ⟨j,rfl⟩
  · exact (two t a).mp b
  · exact b
  · exact a
  · rw [op_comp,Functor.map_comp_apply]
    exact goodConstant _ _

lemma coreQuasi [D.Quasicategory] : (core D : SSet).Quasicategory := by
  constructor
  intro n i a l r
  obtain ⟨b,h⟩ := Quasicategory.hornFilling' (a ≫ (core D).ι) l r
  have seen (x : Δ[n+2] _⦋1⦌) (hx : x ∈ (horn (n+2) i).obj _) : Good (b.app _ x) := by
    let y : (horn (n+2) i : SSet) _⦋1⦌ := ⟨x,hx⟩
    change Good (((horn (n+2) i).ι ≫ b).app _ y)
    rw [← h]
    exact edgeGood (a.app _ y)
  have hg : ∀ x : Δ[n+2] _⦋1⦌, Good (b.app _ x) := by
    cases n with
    | succ k => exact fun x => seen x (by rw [horn_obj_eq_univ i 1 (by omega)]; trivial)
    | zero =>
      have ei : i = 1 := by fin_cases i <;> first | rfl | contradiction
      have side (j : Fin 3) (hj : i ≠ j) : Good (D.δ j (SSet.yonedaEquiv b)) := by
        change Good (D.map (SimplexCategory.δ j).op (b.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))))
        rw [← NatTrans.naturality_apply]
        apply seen
        apply (objEquiv_symm_δ_mem_horn_iff j i).mpr
        exact hj.symm
      have a₂ := side 2 (by rw [ei]; decide)
      have a₀ := side 0 (by rw [ei]; decide)
      have k := triangleMem _ a₂ ((two _ a₂).mpr a₀)
      intro x
      have q := k (stdSimplex.objEquiv x)
      rwa [stdSimplex.map_objEquiv_op_apply,Equiv.symm_apply_apply] at q
  have hb : Subcomplex.range b ≤ core D := by
    rintro m _ ⟨z,rfl⟩ g
    rw [← NatTrans.naturality_apply]
    exact hg _
  exact ⟨Subcomplex.lift b hb,(cancel_mono (core D).ι).mp h⟩

lemma coreKan [D.Quasicategory] : (core D : SSet).KanComplex := by
  have := coreQuasi (D := D)
  apply kanOfGood
  apply all_of_split
  intro e
  obtain ⟨t,l,r⟩ := outerTwo (edgeGood e)
    (δ_comp_σ_succ_apply (S := D) 0 (D.δ 1 e.val))
  exact ⟨⟨t,triangleMem t (l.symm ▸ edgeGood e) (r.symm ▸ goodConstant _ _)⟩,
    Subtype.ext l,Subtype.ext r⟩

open MonoidalClosed LongHom
variable {A : SSet.{v}} {m l : SimplexCategory}

def asFamily (A D : SSet.{v}) (m : SimplexCategory) :
    (Mapping A D).obj (op m) ≃ Family m A D where
  toFun z := (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm z)
  invFun f := SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ f))
  left_inv z := by
    dsimp only
    rw [← Category.assoc,SymmetricCategory.symmetry,Category.id_comp,curry_uncurry,Equiv.apply_symm_apply]
  right_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply,uncurry_curry,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]

lemma asFamily_nat (z : (Mapping A D).obj (op m)) (e : l ⟶ m) :
    asFamily A D l ((Mapping A D).map e.op z) =
      (stdSimplex.map e ▷ A) ≫ asFamily A D m z := by
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm _) =
    _ ≫ (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm z)
  rw [← yonedaEquiv_symm_naturality_left,uncurry_natural_left]
  rfl

lemma evaluatedEdge (z : (Mapping A D).obj (op m)) (e : ⦋1⦌ ⟶ m) (x : Vertex A) :
    (MappingCore.evaluate D x).app _ ((Mapping A D).map e.op z) =
      (asFamily A D m z).app _ (stdSimplex.objEquiv.symm e,A.σ 0 x) := by
  let y := (Mapping A D).map e.op z
  have h : (MappingCore.evaluate D x).app _ y =
      (asFamily A D ⦋1⦌ y).app _ (stdSimplex.objEquiv.symm (𝟙 _),A.σ 0 x) := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((MappingCore.evaluate D x).app _ y),
      Prism.evaluate_un]
    have a : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
    change (Prism.un y).app _ (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,_) = _
    rw [a]; rfl
  unfold y at h
  rw [h,asFamily_nat]
  rfl

theorem mem_iff [D.Quasicategory] (z : (Mapping A D).obj (op m)) :
    z ∈ (core (Mapping A D)).obj _ ↔ CoreFamily (asFamily A D m z) := by
  constructor
  · intro h e x
    rw [← evaluatedEdge]
    exact good_map _ (h e)
  · intro h e
    apply detect
    intro x
    rw [evaluatedEdge]
    exact h e x

/-- Extend a compatible system of core families across the missing long hom. -/
theorem fillCore [D.Quasicategory] {n : SimplexCategory} {a b i : Index n}
    (ha : a < i) (hb : i < b)
    (p : ∀ m, (box.{v} a b i : SSet).obj (op m) → Family m A D)
    (inv : ∀ m x, CoreFamily (p m x))
    (nat : ∀ m x l (e : l ⟶ m), p l ((box a b i : SSet).map e.op x) =
      (stdSimplex.map e ▷ A) ≫ p m x) :
    ∃ q : ∀ m, (cube.{v} a b).obj (op m) → Family m A D,
      (∀ m x, CoreFamily (q m x)) ∧
      (∀ m x l (e : l ⟶ m), q l ((cube a b).map e.op x) = (stdSimplex.map e ▷ A) ≫ q m x) ∧
      ∀ m x, q m ((box a b i).ι.app (op m) x) = p m x := by
  let P : (box a b i : SSet) ⟶ (core (Mapping A D) : SSet) :=
    { app := fun m => ↾fun x => ⟨(asFamily A D m.unop).symm (p _ x),
        (mem_iff _).mpr (by rw [Equiv.apply_symm_apply]; exact inv _ _)⟩
      naturality := by
        intro m l e
        ext x
        apply Subtype.ext
        apply (asFamily A D l.unop).injective
        change asFamily A D l.unop ((asFamily A D l.unop).symm (p _ ((box a b i : SSet).map e x))) =
          asFamily A D l.unop ((Mapping A D).map e.unop.op ((asFamily A D m.unop).symm (p _ x)))
        rw [asFamily_nat _ e.unop,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
        exact nat _ _ _ e.unop }
  have : (Mapping A D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := coreKan (D := Mapping A D)
  obtain ⟨Q,h⟩ := extension ha hb P
  refine ⟨fun m x => asFamily A D m (Q.app _ x).val,
    fun _ _ => (mem_iff _).mp (Q.app _ _).property,?_,?_⟩
  · intro m x l e
    dsimp only
    rw [NatTrans.naturality_apply]
    exact asFamily_nat _ _
  · intro m x
    change asFamily _ _ _ (((box a b i).ι ≫ Q).app _ x).val = _
    rw [h]
    exact Equiv.apply_symm_apply _ _

variable {B : SSet.{v}}

def chain (p : Family m A B) (q : Family m B D) : Family m A D :=
  lift (fst _ _) p ≫ q

lemma chainCore {p : Family m A B} {q : Family m B D} (hp : CoreFamily p)
    (hq : CoreFamily q) : CoreFamily (chain p q) := by
  intro e x
  let y := p.app _ (stdSimplex.objEquiv.symm e,A.σ 0 x)
  let E := stdSimplex.{v}.obj m
  let u : E _⦋1⦌ := stdSimplex.objEquiv.symm e
  let t : (E ⊗ B) _⦋2⦌ := (E.σ 1 u,B.σ 0 y)
  have l : Good (D.δ 2 (q.app _ t)) := by
    rw [← δ_naturality_apply]
    change Good (q.app _ (E.δ 2 (E.σ 1 u),B.δ 2 (B.σ 0 y)))
    rw [show E.δ 2 (E.σ 1 u) = u from δ_comp_σ_succ_apply 1 u,
      show B.δ 2 (B.σ 0 y) = B.σ 0 (B.δ 1 y) from δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y]
    exact hq e _
  have r : Good (D.δ 0 (q.app _ t)) := by
    rw [← δ_naturality_apply]
    change Good (q.app _ (E.δ 0 (E.σ 1 u),B.δ 0 (B.σ 0 y)))
    rw [show B.δ 0 (B.σ 0 y) = y from δ_comp_σ_self_apply 0 y,
      show E.δ 0 (E.σ 1 u) = E.σ 0 (E.δ 0 u) from δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) u]
    let v := E.δ 0 u
    have w := good_map (lift (SSet.const v) (𝟙 B) ≫ q) (show Good y from hp e x)
    have a : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
    change Good (q.app _ (E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v,y)) at w
    rw [a] at w
    exact w
  have h := (two _ l).mpr r
  rw [← δ_naturality_apply] at h
  change Good (q.app _ (E.δ 1 (E.σ 1 u),B.δ 1 (B.σ 0 y))) at h
  rw [show E.δ 1 (E.σ 1 u) = u from δ_comp_σ_self_apply 1 u,
    show B.δ 1 (B.σ 0 y) = y from δ_comp_σ_succ_apply 0 y] at h
  exact h

end Equivalences

namespace CategoryHorn
open MotMappingCore LongHom Equivalences
abbrev Cell := CoherentSimplex Quasicategory.{v} true
variable {n m : SimplexCategory} {i a b c : Index n} {s t r : Flag n m}
    (lo : 0 < i) (large : 2 ≤ n.len) (hi : i < Fin.last n.len)
    (H : (horn n.len i : SSet) ⟶ Categories.{v})

def face (p : n ⟶ n) (d : Missing i p) : Cell.{v} n := H.app _ (inHorn p d)

lemma fixed {p q : n ⟶ n} (d : Missing i p) (k : Missing i q) (w : p ≫ q = p) :
    face H p d = (face H q k).restrict p := by
  change H.app _ (inHorn p d) = Categories.map p.op (H.app _ (inHorn q k))
  rw [← NatTrans.naturality_apply]
  exact congrArg (H.app _) (Subtype.ext (congrArg stdSimplex.objEquiv.symm w.symm))

include large hi in
lemma missPoint (a : Index n) : Missing i (n.const n a) := by
  by_cases e : a = Fin.last n.len
  · let j : Index n := ⟨if i.val = 0 then 1 else 0,by split <;> omega⟩
    refine ⟨j,?_,fun _ => show a ≠ j from ?_⟩
    · simp only [j, ne_eq, Fin.ext_iff]; split <;> omega
    · subst a; simp only [j, ne_eq, Fin.ext_iff, Fin.val_last]; split <;> omega
  exact ⟨_,hi.ne',fun _ => e⟩

include large hi in
def obj (a : Index n) := (face H _ (missPoint large hi a)).ob a

lemma obj_eq {p : n ⟶ n} (d : Missing i p) (e : p.toOrderHom a = a) :
    obj large hi H a = (face H p d).ob a := by
  have w : n.const n a ≫ p = n.const n a := by ext : 2; funext j; exact e
  exact congrArg (fun X => X.ob a) (fixed H (missPoint large hi a) d w)

lemma act_eq {X Y : Cell.{v} n} {a' b' : Index n} {s' : Flag n m}
    (h : Admissible a b s) (k : Admissible a' b' s')
    (e : X = Y) (l : a = a') (r : b = b') (u : s = s') :
    HEq (X.act a b m s h) (Y.act a' b' m s' k) := by subst_vars; rfl

def move {A B X Y : SSet.{v}} (l : A = X) (r : B = Y) (f : Family m X Y) :
    Family m A B := (𝟙 _ ⊗ₘ eqToHom l) ≫ f ≫ eqToHom r.symm

lemma move_heq {A B X Y : SSet.{v}} (l : A = X) (r : B = Y) (f : Family m X Y) :
    HEq (move l r f) f := by
  subst_vars
  simp [move]

lemma obtainVisible (h : Admissible a b s) (v : Visible i s) :
    ∃ f : Family m (obj large hi H a).val (obj large hi H b).val,
      ∀ (q : n ⟶ n) (k : Missing i q), Fixes q s → HEq f ((face H q k).act _ _ _ _ h) := by
  obtain ⟨p,d,j,g⟩ := adapted h v
  let l := congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).1))
  let r := congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).2.1))
  refine ⟨move l r ((face H p d).act _ _ _ _ h),fun q k w => (move_heq l r _).trans ?_⟩
  rw [fixed H d k (g q w)]
  exact act_eq (admissible_image p h) h rfl (j 0 _ (h.2 0).1) (j 0 _ (h.2 0).2.1) (fix_image j)

def visible (h : Admissible a b s) (v : Visible i s) := (obtainVisible large hi H h v).choose

lemma readVisible (h : Admissible a b s) (v : Visible i s)
    {q : n ⟶ n} (k : Missing i q) (w : Fixes q s) :
    HEq (visible large hi H h v) ((face H q k).act _ _ _ _ h) :=
  (obtainVisible large hi H h v).choose_spec q k w

section Move
variable {A B C X Y Z : SSet.{v}} {l : SimplexCategory}

lemma carryInv (a : A = X) (b : B = Y) {p : Family m A B} {q : Family m X Y}
    (e : HEq p q) (h : CoreFamily q) : CoreFamily p := by
  subst_vars; exact h

lemma carryNat (a : A = X) (b : B = Y) {p : Family m A B} {q : Family m X Y}
    {p' : Family l A B} {q' : Family l X Y} (f : l ⟶ m)
    (e : HEq p q) (d : HEq p' q') (h : q' = (stdSimplex.map f ▷ X) ≫ q) :
    p' = (stdSimplex.map f ▷ A) ≫ p := by
  subst_vars; rfl

lemma carryUnit (a : A = X) {p : Family m A A} {q : Family m X X}
    (e : HEq p q) (h : ∀ x, run q x = x) : ∀ x, run p x = x := by
  subst_vars; exact h

lemma carryComp (a : A = X) (b : B = Y) (c : C = Z)
    {p : Family m A B} {q : Family m X Y}
    {p' : Family m B C} {q' : Family m Y Z}
    {p'' : Family m A C} {q'' : Family m X Z}
    (e : HEq p q) (d : HEq p' q') (k : HEq p'' q'')
    (h : ∀ x, run q'' x = run q' (run q x)) : ∀ x, run p'' x = run p' (run p x) := by
  subst_vars; exact h

lemma run_ext {f g : Family m A B}
    (h : ∀ (l : SimplexCategory) (e : l ⟶ m) x,
      run ((stdSimplex.map e ▷ A) ≫ f) x = run ((stdSimplex.map e ▷ A) ≫ g) x) : f = g := by
  ext l z
  obtain ⟨u,x⟩ := z
  obtain ⟨e,rfl⟩ := stdSimplex.objEquiv.symm.surjective u
  have k := h _ e x
  change f.app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ e),x) = g.app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ e),x) at k
  rwa [Category.id_comp] at k
end Move

lemma visibleInv (h : Admissible a b s) (v : Visible i s) : CoreFamily (visible large hi H h v) := by
  obtain ⟨p,d,j,_⟩ := adapted h v
  exact carryInv (congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).1)))
    (congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).2.1)))
    (readVisible large hi H h v d j) ((face H p d).inv _ _ _ _ _ rfl)

lemma visibleNat (h : Admissible a b s) (v : Visible i s)
    {l : SimplexCategory} (f : l ⟶ m) (k : Admissible a b (s ∘ f.toOrderHom)) :
    visible large hi H k (visible_restrict v f) =
      (stdSimplex.map f ▷ _) ≫ visible large hi H h v := by
  obtain ⟨p,d,j,_⟩ := adapted h v
  exact carryNat (congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).1)))
    (congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).2.1))) f
    (readVisible large hi H h v d j) (readVisible large hi H k _ d (fun _ => j _))
    ((face H p d).natural _ _ _ _ _ _ f k)

lemma visibleUnit (h : Admissible a a s) (v : Visible i s) :
    ∀ x, run (visible large hi H h v) x = x := by
  obtain ⟨p,d,j,_⟩ := adapted h v
  exact carryUnit (congrArg Subtype.val (obj_eq large hi H d (j 0 _ (h.2 0).1)))
    (readVisible large hi H h v d j) ((face H p d).unit _ _ _ h (singletonFlag h))

lemma visibleComp (h : Admissible a b s) (g : Admissible b c t) (k : Admissible a c r)
    (u : Visible i s) (v : Visible i t) (w : Visible i r) (e : ∀ j, r j = s j ∪ t j) :
    ∀ x, run (visible large hi H k w) x =
      run (visible large hi H g v) (run (visible large hi H h u) x) := by
  obtain ⟨p,d,j,_⟩ := adapted k w
  have l : Fixes p s := fun m z hz => j m z (by rw [e]; exact Or.inl hz)
  have r' : Fixes p t := fun m z hz => j m z (by rw [e]; exact Or.inr hz)
  exact carryComp (congrArg Subtype.val (obj_eq large hi H d (l 0 _ (h.2 0).1)))
    (congrArg Subtype.val (obj_eq large hi H d (l 0 _ (h.2 0).2.1)))
    (congrArg Subtype.val (obj_eq large hi H d (j 0 _ (k.2 0).2.1)))
    (readVisible large hi H h u d l) (readVisible large hi H g v d r') (readVisible large hi H k w d j)
    ((face H p d).comp _ _ _ _ _ _ _ h g k e)

lemma preFlag (h : Admissible a b s) {l : SimplexCategory} (f : l ⟶ m) :
    Admissible a b (s ∘ f.toOrderHom) :=
  ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩

lemma visibleChain (h : Admissible a b s) (g : Admissible b c t) (k : Admissible a c r)
    (u : Visible i s) (v : Visible i t) (w : Visible i r) (e : ∀ j, r j = s j ∪ t j) :
    visible large hi H k w = chain (visible large hi H h u) (visible large hi H g v) := by
  apply run_ext
  intro l f x
  have q := visibleComp large hi H (preFlag h f) (preFlag g f) (preFlag k f)
    (visible_restrict u f) (visible_restrict v f) (visible_restrict w f) (fun j => e _) x
  rw [visibleNat large hi H h,visibleNat large hi H g,visibleNat large hi H k] at q
  exact q

def along (h : Admissible a b s) (d : Cut i a b s) :=
  chain (visible large hi H (d.lhs h) d.left) (visible large hi H (d.rhs h) d.right)

lemma alongLE (h : Admissible a b s) (d e : Cut i a b s) (le : d.j ≤ e.j) :
    along large hi H h d = along large hi H h e := by
  let k := part_ok h.1 d.mem e.mem le
  have v : Visible i (part s d.j e.j) := by
    obtain ⟨j,nj,hj⟩ := d.right
    exact ⟨j,nj,fun t z => hj t ⟨z.1,z.2.1,z.2.2.trans ((h.2 t).2.2 (e.mem t)).2⟩⟩
  unfold along
  rw [visibleChain large hi H k (e.rhs h) (d.rhs h) v e.right d.right
      (part_join s le ((h.2 0).2.2 (e.mem 0)).2),
    visibleChain large hi H (d.lhs h) k (e.lhs h) d.left v e.left
      (part_join s ((h.2 0).2.2 (d.mem 0)).1 le)]
  rfl

lemma alongEq (h : Admissible a b s) (d e : Cut i a b s) :
    along large hi H h d = along large hi H h e :=
  (le_total d.j e.j).elim (alongLE large hi H h d e) (fun p => (alongLE large hi H h e d p).symm)

lemma alongVisible (h : Admissible a b s) (v : Visible i s) (d : Cut i a b s) :
    along large hi H h d = visible large hi H h v := by
  symm
  apply visibleChain
  intro j
  rw [← part_join s ((h.2 j).2.2 (d.mem j)).1 ((h.2 j).2.2 (d.mem j)).2]
  exact (Set.inter_eq_self_of_subset_left (h.2 j).2.2).symm

lemma alongNat (h : Admissible a b s) (d : Cut i a b s)
    {l : SimplexCategory} (f : l ⟶ m) (e : Cut i a b (s ∘ f.toOrderHom)) :
    along large hi H (preFlag h f) e = (stdSimplex.map f ▷ _) ≫ along large hi H h d := by
  rw [alongEq large hi H _ e (d.restrict f)]
  exact congrArg₂ chain (visibleNat large hi H (d.lhs h) d.left f (preFlag (d.lhs h) f))
    (visibleNat large hi H (d.rhs h) d.right f (preFlag (d.rhs h) f))

include lo hi in
lemma wide : 2 ≤ n.len := by
  change 0 < i.val at lo
  change i.val < n.len at hi
  omega

lemma completePair (a b : Index n) :
    ∃ q : ∀ m (s : Flag n m), Admissible a b s →
        Family m (obj (wide lo hi) hi H a).val (obj (wide lo hi) hi H b).val,
      (∀ m s h, CoreFamily (q m s h)) ∧
      (∀ m s h l (f : l ⟶ m), q l _ (preFlag h f) = (stdSimplex.map f ▷ _) ≫ q m s h) ∧
      ∀ m s h, Supplied i a b s → ∀ d, q m s h = along (wide lo hi) hi H h d := by
  have hb := (obj (wide lo hi) hi H b).property
  by_cases e : a = 0 ∧ b = Fin.last n.len
  · obtain ⟨rfl,rfl⟩ := e
    let p := fun (m : SimplexCategory) (x : (box.{v} 0 (Fin.last n.len) i : SSet).obj (op m)) =>
      along (wide lo hi) hi H x.val.down.property
        (hasCut lo hi x.val.down.property (.inr (.inr x.property))).some
    have inv : ∀ m x, CoreFamily (p m x) :=
      fun _ _ => chainCore (visibleInv (wide lo hi) hi H _ _) (visibleInv (wide lo hi) hi H _ _)
    obtain ⟨q,k,u,w⟩ := fillCore lo hi p inv (fun m x l f => alongNat (wide lo hi) hi H _ _ f _)
    refine ⟨fun m s h => q m ⟨⟨s,h⟩⟩,fun _ _ _ => k _ _,fun m s h l f => u m ⟨⟨s,h⟩⟩ l f,?_⟩
    intro m s h hs d
    have known : Known 0 (Fin.last n.len) i s :=
      (hs.resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl)
    exact (w m ⟨⟨⟨s,h⟩⟩,known⟩).trans (alongEq (wide lo hi) hi H h _ d)
  · have v : a ≠ 0 ∨ b ≠ Fin.last n.len := not_and_or.mp e
    exact ⟨fun _ _ h => visible (wide lo hi) hi H h (shortVisible lo hi h v),
      fun _ _ _ => visibleInv (wide lo hi) hi H _ _,fun _ _ h _ f => visibleNat (wide lo hi) hi H h _ f _,
      fun _ _ h _ d => (alongVisible (wide lo hi) hi H h _ d).symm⟩

def action (h : Admissible a b s) := (completePair lo hi H a b).choose _ _ h

lemma agrees (h : Admissible a b s) (v : Visible i s) :
    action lo hi H h = visible (wide lo hi) hi H h v :=
  ((completePair lo hi H a b).choose_spec.2.2 _ _ h (supplied_visible h v) (atStart h v)).trans
    (alongVisible (wide lo hi) hi H h v _)

lemma unit (h : Admissible a a s) : ∀ x, run (action lo hi H h) x = x := by
  have v := shortVisible lo hi h (by
    by_cases w : a = 0
    · exact .inr (w ▸ (lo.trans hi).ne)
    · exact .inl w)
  rw [agrees lo hi H h v]
  exact visibleUnit (wide lo hi) hi H h v

lemma composition (h : Admissible a b s) (g : Admissible b c t) (k : Admissible a c r)
    (e : ∀ j, r j = s j ∪ t j) :
    ∀ x, run (action lo hi H k) x = run (action lo hi H g) (run (action lo hi H h) x) := by
  by_cases l : a = b
  · subst b
    have eq : r = t := by
      funext j
      rw [e,singletonFlag h,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    intro x
    rw [unit lo hi H h]
  by_cases w : b = c
  · subst c
    have eq : r = s := by
      funext j
      rw [e,singletonFlag g,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    intro x
    rw [unit lo hi H g]
  have ab := lt_of_le_of_ne (((h.2 0).2.2 (h.2 0).2.1).1) l
  have bc := lt_of_le_of_ne (((g.2 0).2.2 (g.2 0).2.1).1) w
  have u := shortVisible lo hi h (.inr (bc.trans_le (Fin.le_last _)).ne)
  have v := shortVisible lo hi g (.inl (lt_of_le_of_lt (Fin.zero_le _) ab).ne')
  have mem : ∀ j, b ∈ r j := fun j => by rw [e]; exact Or.inl (h.2 j).2.1
  obtain ⟨p,q⟩ := parts_of_union h g e
  let d : Cut i a c r := ⟨b,mem,p.symm ▸ u,q.symm ▸ v⟩
  have z := (completePair lo hi H a c).choose_spec.2.2 _ _ k
    (.inr (.inr ⟨b,ab,bc,.inl mem⟩)) d
  have eq : action lo hi H k = chain (action lo hi H h) (action lo hi H g) := by
    rw [agrees lo hi H h u,agrees lo hi H g v]
    refine z.trans ?_
    unfold along
    dsimp only [d]
    congr 1 <;> congr 1
  rw [eq]
  intro x
  rfl

def filler : Cell.{v} n where
  ob := obj (wide lo hi) hi H
  act _ _ _ _ h := action lo hi H h
  inv a b _ _ h _ := (completePair lo hi H a b).choose_spec.1 _ _ h
  natural a b _ _ h l f _ := (completePair lo hi H a b).choose_spec.2.1 _ _ h l f
  unit _ _ _ h _ := unit lo hi H h
  comp _ _ _ _ _ _ _ h g k e := composition lo hi H h g k e

lemma cell_ext {X Y : Cell.{v} n} (e : X.ob = Y.ob)
    (w : ∀ a b m s h, HEq (X.act a b m s h) (Y.act a b m s h)) : X = Y := by
  apply CoherentSimplex.ext_act e
  cases X
  cases Y
  dsimp only at e w ⊢
  subst_vars
  apply heq_of_eq
  funext a b m s h
  exact eq_of_heq (w a b m s h)

lemma compare {l : SimplexCategory} (f : l ⟶ n) {p : n ⟶ n} (d : Missing i p)
    (k : ∀ x, p.toOrderHom (f.toOrderHom x) = f.toOrderHom x) :
    (filler lo hi H).restrict f = (face H p d).restrict f := by
  apply cell_ext
  · exact funext fun a => obj_eq (wide lo hi) hi H d (k a)
  intro a b m s h
  have w : Fixes p (imageFlag f s) := by
    rintro t _ ⟨x,_,rfl⟩
    exact k x
  have v : Visible i (imageFlag f s) := by
    obtain ⟨j,e,t⟩ := d
    exact ⟨j,e,fun l u => t j (w l j u)⟩
  exact (heq_of_eq (agrees lo hi H (admissible_image f h) v)).trans
    (readVisible (wide lo hi) hi H _ v d w)

lemma fills : H = (horn n.len i).ι ≫
    SSet.yonedaEquiv.symm (show Categories.{v}.obj (op n) from filler lo hi H) := by
  ext l z
  let f : l.unop ⟶ n := stdSimplex.objEquiv z.val
  have v : ∃ j, j ≠ i ∧ ∀ x, f.toOrderHom x ≠ j := by
    have h := z.property
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at h
    obtain ⟨j,hj⟩ := h
    exact ⟨j,fun e => hj (.inr e),fun x e => hj (.inl ⟨x,e⟩)⟩
  obtain ⟨p,d,k⟩ := coverRange f v
  change H.app _ z = (filler lo hi H).restrict f
  rw [compare lo hi H f d k]
  change H.app l z = Categories.map f.op (H.app _ (inHorn p d))
  rw [← NatTrans.naturality_apply]
  apply congrArg (H.app l)
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext j
  exact (k j).symm

theorem categoriesQuasi : Quasicategory Categories.{v} := by
  constructor
  intro n i h l r
  exact ⟨_,fills (n := ⦋n+2⦌) l r h⟩

end CategoryHorn
namespace SeveralVariables
open MotMappingCore Pointwise Equivalences
open LongHom
section Flags
variable {n : SimplexCategory} {a b c : Index n}

lemma coversVertices (l : a < b) (r : b < c) :
    Function.Surjective ((box.{v} a c a).ι.app (op ⦋0⦌)) := by
  intro x
  refine ⟨⟨x, b,l,r,?_⟩,rfl⟩
  by_cases h : b ∈ x.down.val 0
  · exact .inl fun t => Subsingleton.elim (0 : Fin 1) t ▸ h
  · exact .inr ⟨l.ne',fun t => Subsingleton.elim (0 : Fin 1) t ▸ h⟩

/-- The face where the first interior index is present. -/
def prepend (l : a < b) (r : b < c) : cube.{v} b c ⟶ cube.{v} a c where
  app m := ↾fun x => ⟨⟨fun t => insert a (x.down.val t),
    fun _ _ h => Set.insert_subset_insert (x.down.property.1 h),fun t =>
    ⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (x.down.property.2 t).2.1,by
      intro j hj
      rcases hj with e|e
      · subst j; exact ⟨le_rfl,(l.trans r).le⟩
      · have q := (x.down.property.2 t).2.2 e
        exact ⟨l.le.trans q.1,q.2⟩⟩⟩⟩
  naturality := by intros; rfl

end Flags
end SeveralVariables
end GeoVolumeTwo.MotExtensionStrongRestriction

namespace GeoVolumeTwo.MotExtensionStrongRestriction.CategoryHorn
open Mot GeoVolumeTwo.MotMappingCore LongHom Equivalences MonoidalClosed

/- For the left outer horn in dimension k+2, only the two homs
   (1,last) and (0,last) require extra data. A cut splits a flag
   into two flags each already visible in the given horn. -/

/- Maps on flag cubes and their agreement with supplied faces. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable {a b c : (Index ⦋k+2⦌)} {s t r : Flag ⦋k+2⦌ m}
abbrev Horn (k : ℕ) := (Λ[k+2,0] : SSet) ⟶ Categories.{v}
variable (H : Horn.{v} k)
lemma big (k : ℕ) : 2 ≤ ⦋k+2⦌.len := Nat.le_add_left _ _
lemma pos (k : ℕ) : (0 : Fin (k+2+1)) < Fin.last (k+2) := Fin.last_pos
abbrev O (a : (Index ⦋k+2⦌)) := (obj (n := ⦋k+2⦌) (big k) (pos k) H a).val
abbrev read (h : Admissible a b s) (v : Visible 0 s) :=
  visible (big k) (pos k) H h v
abbrev viaCut (h : Admissible a b s) (d : Cut 0 a b s) :=
  along (big k) (pos k) H h d

def short (a b : (Index ⦋k+2⦌)) := b ≠ (Fin.last (k+2)) ∨ 1 < a

lemma seen (h : Admissible a b s) (w : short a b) : Visible 0 s := by
  rcases w with e|e
  · exact ⟨_,(pos k).ne',fun t ht => e (le_antisymm (Fin.le_last _) ((h.2 t).2.2 ht).2)⟩
  exact ⟨1,Fin.zero_lt_one.ne',fun t ht => e.not_ge ((h.2 t).2.2 ht).1⟩

lemma diag (a : (Index ⦋k+2⦌)) : short a a := by
  by_cases e : a = (Fin.last (k+2))
  · subst a; right; change 1 < k+2; omega
  exact .inl e

abbrev SpaceAt (a b : (Index ⦋k+2⦌)) := (core (Mapping (O H a) (O H b)) : SSet)

def get {X : SSet.{v}} (F : X ⟶ SpaceAt H a b) (x : X.obj (op m)) :=
  asFamily _ _ m (F.app _ x).val

lemma getNat {X : SSet.{v}} (F : X ⟶ SpaceAt H a b) (x : X.obj (op m)) (f : l ⟶ m) :
    get H F (X.map f.op x) = (stdSimplex.map f ▷ _) ≫ get H F x := by
  unfold get
  rw [NatTrans.naturality_apply]
  exact asFamily_nat _ _

def pack {X : SSet.{v}} (p : ∀ m, X.obj (op m) → Family m (O H a) (O H b))
    (inv : ∀ m x, CoreFamily (p m x))
    (nat : ∀ m x l (e : l ⟶ m), p l (X.map e.op x) = (stdSimplex.map e ▷ _) ≫ p m x) :
    X ⟶ SpaceAt H a b where
  app m := ↾fun x => ⟨(asFamily _ _ _).symm (p _ x),by
    have := (obj (n := ⦋k+2⦌) (big k) (pos k) H b).property
    exact (mem_iff _).mpr (by rw [Equiv.apply_symm_apply]; exact inv _ _)⟩
  naturality := by
    intro m l e
    ext x
    apply Subtype.ext
    apply (asFamily _ _ l.unop).injective
    change asFamily _ _ l.unop ((asFamily _ _ l.unop).symm (p _ (X.map e x))) =
      asFamily _ _ l.unop ((Mapping _ _).map e.unop.op ((asFamily _ _ m.unop).symm (p _ x)))
    rw [asFamily_nat _ e.unop,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact nat _ _ _ e.unop

lemma getPack {X : SSet.{v}} (p : ∀ m, X.obj (op m) → Family m (O H a) (O H b))
    inv nat (x : X.obj (op m)) : get H (pack H p inv nat) x = p m x :=
  Equiv.apply_symm_apply _ _

abbrev elt (h : Admissible a b s) : (cube.{v} a b).obj (op m) := ⟨⟨s,h⟩⟩

def Fits (F : cube a b ⟶ SpaceAt H a b) : Prop :=
  ∀ {m} {s : Flag ⦋k+2⦌ m} (h : Admissible a b s) (d : Cut 0 a b s),
    get H F (elt h) = viaCut H h d

def ordinary (w : short a b) : cube a b ⟶ SpaceAt H a b :=
  pack H (fun _ x => read H x.down.property (seen x.down.property w))
    (fun _ _ => visibleInv _ _ H _ _) (fun _ _ _ f => visibleNat _ _ H _ _ f _)

lemma ordinaryFits (w : short a b) : Fits H (ordinary H w) := by
  intro m s h d
  unfold ordinary
  erw [getPack]
  exact (alongVisible _ _ H h _ d).symm

lemma agreesRead {F : cube a b ⟶ SpaceAt H a b} (fit : Fits H F)
    (h : Admissible a b s) (v : Visible 0 s) : get H F (elt h) = read H h v :=
  (fit h (atStart h v)).trans (alongVisible _ _ H h v _)
end LeftHorn

/- Assembly of a coherent simplex from the two missing homs. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable {a b c : (Index ⦋k+2⦌)} {s t r : Flag ⦋k+2⦌ m}
variable (H : Horn.{v} k)
lemma oneLast (k : ℕ) : (1 : (Index ⦋k+2⦌)) < (Fin.last (k+2)) := by change 1 < k+2; omega

structure Pair where
  upper : cube 1 (Fin.last (k+2)) ⟶ SpaceAt H 1 (Fin.last (k+2))
  lower : cube 0 (Fin.last (k+2)) ⟶ SpaceAt H 0 (Fin.last (k+2))
  up : Fits H upper
  low : Fits H lower
  join : ∀ {m} {s t r : Flag ⦋k+2⦌ m} (h : Admissible 0 1 s) (g : Admissible 1 (Fin.last (k+2)) t)
    (w : Admissible 0 (Fin.last (k+2)) r), (∀ j, r j = s j ∪ t j) →
    get H lower (elt w) = chain (read H h (seen h (.inl (oneLast k).ne))) (get H upper (elt g))

variable (p : Pair H)
include p in
lemma select (a b : (Index ⦋k+2⦌)) : ∃ F : cube a b ⟶ SpaceAt H a b, Fits H F ∧
    (a = 1 → b = (Fin.last (k+2)) → HEq F p.upper) ∧ (a = 0 → b = (Fin.last (k+2)) → HEq F p.lower) := by
  by_cases e : b = (Fin.last (k+2))
  · subst b
    by_cases u : a = 1
    · subst a; exact ⟨_,p.up,fun _ _ => HEq.rfl,fun h => (Fin.zero_lt_one.ne' h).elim⟩
    by_cases z : a = 0
    · subst a; exact ⟨_,p.low,fun h => (Fin.zero_lt_one.ne h).elim,fun _ _ => HEq.rfl⟩
    have l : 1 < a := by
      have ha := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm z)
      apply lt_of_le_of_ne _ (Ne.symm u)
      exact ha
    exact ⟨_,ordinaryFits H (.inr l),fun h => (u h).elim,fun h => (z h).elim⟩
  exact ⟨_,ordinaryFits H (.inl e),fun _ h => (e h).elim,fun _ h => (e h).elim⟩

def useMap (a b : (Index ⦋k+2⦌)) := (select H p a b).choose
def act (h : Admissible a b s) := get H (useMap H p a b) (elt h)
lemma agree (h : Admissible a b s) (v : Visible 0 s) : act H p h = read H h v :=
  agreesRead H (select H p a b).choose_spec.1 h v

lemma unitAct (h : Admissible a a s) : ∀ x, run (act H p h) x = x := by
  rw [agree H p h (seen h (diag a))]
  exact visibleUnit _ _ H h _

lemma compAct (h : Admissible a b s) (g : Admissible b c t) (w : Admissible a c r)
    (e : ∀ j, r j = s j ∪ t j) :
    ∀ x, run (act H p w) x = run (act H p g) (run (act H p h) x) := by
  by_cases l : a = b
  · subst b
    have eq : r = t := by
      funext j
      rw [e,singletonFlag h,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    intro x
    rw [unitAct H p h]
  by_cases z : b = c
  · subst c
    have eq : r = s := by
      funext j
      rw [e,singletonFlag g,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    intro x
    rw [unitAct H p g]
  have ab := lt_of_le_of_ne (((h.2 0).2.2 (h.2 0).2.1).1) l
  have bc := lt_of_le_of_ne (((g.2 0).2.2 (g.2 0).2.1).1) z
  have u := seen h (.inl (bc.trans_le (Fin.le_last _)).ne)
  rw [agree H p h u]
  suffices act H p w = chain (read H h u) (act H p g) by rw [this]; intro; rfl
  by_cases d : short b c
  · have v := seen g d
    have mem : ∀ j, b ∈ r j := fun j => by rw [e]; exact Or.inl (h.2 j).2.1
    obtain ⟨x,y⟩ := parts_of_union h g e
    let cut : Cut 0 a c r := ⟨b,mem,x.symm ▸ u,y.symm ▸ v⟩
    rw [agree H p g v]
    refine ((select H p a c).choose_spec.1 w cut).trans ?_
    unfold viaCut along read
    dsimp only [cut]
    congr 1 <;> congr 1
  unfold short at d
  push Not at d
  obtain ⟨rfl,hb⟩ := d
  have be : b = 1 := le_antisymm hb (show 0 < b from (Fin.zero_le _).trans_lt ab)
  subst b
  have ae : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show a.val < 1 from ab)))
  subst a
  have x : useMap H p 1 (Fin.last (k+2)) = p.upper := eq_of_heq ((select H p 1 (Fin.last (k+2))).choose_spec.2.1 rfl rfl)
  have y : useMap H p 0 (Fin.last (k+2)) = p.lower := eq_of_heq ((select H p 0 (Fin.last (k+2))).choose_spec.2.2 rfl rfl)
  unfold act
  rw [x,y]
  exact p.join h g w e

def cell : Cell.{v} ⦋k+2⦌ where
  ob := obj (big k) (pos k) H
  act _ _ _ _ h := act H p h
  inv a b _ _ h _ := by
    have := (obj (n := ⦋k+2⦌) (big k) (pos k) H b).property
    exact (mem_iff _).mp ((useMap H p a b).app _ (elt h)).property
  natural a b _ _ h l f _ := getNat H (useMap H p a b) (elt h) f
  unit _ _ _ h _ := unitAct H p h
  comp _ _ _ _ _ _ _ h g w e := compAct H p h g w e
lemma compare {l : SimplexCategory} (f : l ⟶ ⦋k+2⦌) {phi : ⦋k+2⦌ ⟶ ⦋k+2⦌} (d : Missing 0 phi)
    (fix : ∀ x, phi.toOrderHom (f.toOrderHom x) = f.toOrderHom x) :
    (cell H p).restrict f = (face H phi d).restrict f := by
  apply cell_ext
  · exact funext fun a => obj_eq (big k) (pos k) H d (fix a)
  intro a b m s h
  have w : Fixes phi (imageFlag f s) := by
    rintro t _ ⟨x,_,rfl⟩
    exact fix x
  have v : Visible 0 (imageFlag f s) := by
    obtain ⟨j,e,t⟩ := d
    exact ⟨j,e,fun l u => t j (w l j u)⟩
  exact (heq_of_eq (agree H p (admissible_image f h) v)).trans
    (readVisible (big k) (pos k) H _ v d w)

lemma fills : H = (horn (k+2) 0).ι ≫
    SSet.yonedaEquiv.symm (show Categories.{v}.obj (op ⦋k+2⦌) from cell H p) := by
  ext l z
  let f : l.unop ⟶ ⦋k+2⦌ := stdSimplex.objEquiv z.val
  have v : ∃ j, j ≠ 0 ∧ ∀ x, f.toOrderHom x ≠ j := by
    have h := z.property
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at h
    obtain ⟨j,hj⟩ := h
    exact ⟨j,fun e => hj (.inr e),fun x e => hj (.inl ⟨x,e⟩)⟩
  obtain ⟨phi,d,k⟩ := coverRange f v
  change H.app _ z = (cell H p).restrict f
  rw [compare H p f d k]
  change H.app l z = Categories.map f.op (H.app _ (inHorn phi d))
  rw [← NatTrans.naturality_apply]
  apply congrArg (H.app l)
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext : 2
  funext j
  exact (k j).symm

end LeftHorn

/- Reading individual edges with their endpoint transports. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable {a b c : (Index ⦋k+2⦌)} {s t r : Flag ⦋k+2⦌ m}
variable (H : Horn.{v} k)
def ends (a b : (Index ⦋k+2⦌)) (m : SimplexCategory) : Flag ⦋k+2⦌ m := fun _ => {a,b}
lemma ok (h : a ≤ b) : Admissible a b (ends a b m) :=
  ⟨monotone_const,fun _ => ⟨.inl rfl,.inr rfl,by
    rintro _ (e|e)
    · rw [e]; exact ⟨le_rfl,h⟩
    · change _ = b at e; rw [e]; exact ⟨h,le_rfl⟩⟩⟩

def atZero {A B : SSet.{v}} (p : Family ⦋0⦌ A B) : A ⟶ B :=
  lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 A) ≫ p

lemma constFam {A B : SSet.{v}} (p : Family ⦋0⦌ A B) (m : SimplexCategory) :
    (stdSimplex.map (m.const ⦋0⦌ 0) ▷ A) ≫ p = snd _ _ ≫ atZero p := by
  ext l x
  apply congrArg (p.app l)
  apply Prod.ext
  · apply stdSimplex.ext; intro; exact Subsingleton.elim (α := Fin 1) _ _
  rfl

def direct (e : a ≤ b) (w : Visible 0 (ends a b ⦋0⦌)) : O H a ⟶ O H b :=
  atZero (read H (ok e) w)

lemma directRead (e : a ≤ b) (w : Visible 0 (ends a b ⦋0⦌)) (z : ∀ j, s j = {a,b})
    (h : Admissible a b s) (u : Visible 0 s) :
    read H h u = snd _ _ ≫ direct H e w := by
  have eq : s = ends a b ⦋0⦌ ∘ (m.const ⦋0⦌ 0).toOrderHom := funext z
  subst s
  exact (visibleNat (big k) (pos k) H (ok e) w (m.const ⦋0⦌ 0) h).trans (constFam _ _)

def jfun := direct H (a := 0) (b := 1) Fin.zero_lt_one.le
  (seen (ok Fin.zero_lt_one.le) (.inl (oneLast k).ne))

lemma firstRead (h : Admissible 0 1 s) (u : Visible 0 s) :
    read H h u = snd _ _ ≫ jfun H := by
  apply directRead
  intro j
  ext i
  constructor
  · intro e
    have l : i.val ≤ 1 := ((h.2 j).2.2 e).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with z|z
    · exact .inl (Fin.ext z)
    · exact .inr (Fin.ext z)
  rintro (e|e)
  · rw [e]; exact (h.2 j).1
  change i = 1 at e; rw [e]; exact (h.2 j).2.1

lemma moveEdge {z : Cell.{v} ⦋1⦌} {A B : SSet.{v}} (f : Family ⦋0⦌ A B)
    (l : A = (z.ob 0).val) (r : B = (z.ob 1).val)
    (h : HEq f (z.act 0 1 ⦋0⦌ (fun _ => Set.univ)
      ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
        ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩)) : Represents z (atZero f) := by
  subst A B
  rw [eq_of_heq h]
  exact ⟨rfl,rfl,by simp [atZero,edgeFunctor]⟩

lemma rep (e : a ≤ b) (w : Visible 0 (ends a b ⦋0⦌))
    (f : ⦋1⦌ ⟶ ⦋k+2⦌) (l : f.toOrderHom 0 = a) (r : f.toOrderHom 1 = b)
    (d : stdSimplex.objEquiv.symm f ∈ (Λ[k+2,0] : (Δ[k+2] : SSet.{v+1}).Subcomplex).obj _) :
    Represents (H.app _ ⟨stdSimplex.objEquiv.symm f,d⟩) (direct H e w) := by
  subst a b
  have im (x : Fin 2) : f.toOrderHom x ∈ ends (f.toOrderHom 0) (f.toOrderHom 1) ⦋0⦌ 0 := by
    fin_cases x
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨p,t,u,_⟩ := adapted (ok e) w
  have eq : H.app _ ⟨stdSimplex.objEquiv.symm f,d⟩ = (face H p t).restrict f := by
    change _ = Categories.map f.op (H.app _ (inHorn p t))
    rw [← NatTrans.naturality_apply]
    apply congrArg (H.app _)
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext : 2
    funext x
    exact (u 0 _ (im x)).symm
  rw [eq]
  apply moveEdge
  · exact congrArg Subtype.val (obj_eq (big k) (pos k) H t (u 0 _ (im 0)))
  · exact congrArg Subtype.val (obj_eq (big k) (pos k) H t (u 0 _ (im 1)))
  refine (readVisible (big k) (pos k) H (ok e) w t u).trans ?_
  apply act_eq _ (admissible_image f _) rfl rfl rfl
  funext j
  ext i
  constructor
  · rintro (h|h)
    · exact ⟨0,Set.mem_univ _,h.symm⟩
    · exact ⟨1,Set.mem_univ _,Eq.symm h⟩
  rintro ⟨x,_,rfl⟩
  exact im x
  exact ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
    ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

lemma repUnique {z : Cell.{v} ⦋1⦌} {A B X Y : SSet.{v}} {f : A ⟶ B} {g : X ⟶ Y}
    (h : Represents z f) (u : Represents z g) : A = X ∧ B = Y ∧ HEq f g := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := u
  exact ⟨rfl,rfl,HEq.rfl⟩

open MotYonedaFree.Transport
lemma getVertex {X : SSet.{v}} (F : X ⟶ SpaceAt H a b) (x : Vertex X) :
    unname (F.app _ x).val = atZero (get H F x) := by
  let z := (F.app _ x).val
  change _ = _ ≫ (β_ Δ[0] _).hom ≫ uncurry (SSet.yonedaEquiv.symm z)
  rw [SSet.yonedaEquiv_symm_zero]
  have h : SSet.const (X := Δ[0]) z = SSet.const PUnit.unit ≫ SSet.const (X := 𝟙_ SSet) z := (comp_const _ _).symm
  rw [h,uncurry_natural_left]
  rfl

lemma preFam {A B D : SSet.{v}} (j : A ⟶ B) (x : (Mapping B D).obj (op m)) :
    asFamily A D m (((pre j).app D).app _ x) =
      chain (snd _ _ ≫ j) (asFamily B D m x) := by
  change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm _) = _
  rw [← SSet.yonedaEquiv_symm_comp,uncurry_pre_app]
  rfl
end LeftHorn

/- The endpoint-dual version of MotKan.moveStart fixes the initial face and all sides. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
open MotKan Limits
lemma moveEnd {X Y : SSet.{v}} [Y.KanComplex] (D : X.Subcomplex) (K L : X ⊗ Δ[1] ⟶ Y)
    (e : ι₁ ≫ L = ι₁ ≫ K)
    (h : (D.ι ▷ _) ≫ L = fst _ _ ≫ D.ι ≫ ι₁ ≫ K) :
    ∃ R : X ⊗ Δ[1] ⟶ Y, ι₁ ≫ R = ι₀ ≫ L ∧ ι₀ ≫ R = ι₀ ≫ K ∧
      (D.ι ▷ _) ≫ R = (D.ι ▷ _) ≫ K := by
  let T := SSet.boundary.{v} 1
  let U := D.unionProd T
  let j := Subcomplex.unionProd.ι₁ D T
  let k := Subcomplex.unionProd.ι₂ D T
  let s := Subcomplex.unionProd.isPushout D T
  let t := s.map (tensorRight Δ[1])
  let F := interchange X ≫ both (fst _ _ ≫ ι₀ ≫ K) L
  let G := fst ((D : SSet) ⊗ Δ[1]) Δ[1] ≫ (D.ι ▷ _) ≫ K
  have w : ((D.ι ▷ (T : SSet)) ▷ Δ[1]) ≫ F = (((D : SSet) ◁ T.ι) ▷ Δ[1]) ≫ G := by
    apply sideExt
    · rfl
    · exact h
  let V := t.desc _ _ w
  have vj : (j ▷ _) ≫ V = F := t.inl_desc _ _ w
  have vk : (k ▷ _) ≫ V = G := t.inr_desc _ _ w
  have v : ι₁ ≫ V = U.ι ≫ K := by
    apply s.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,vj]
      apply both_ext
      · rfl
      · exact e
    · change k ≫ _ = k ≫ _
      rw [← ι₁_comp_assoc,vk]
      rfl
  obtain ⟨M,_,m,_⟩ := prism U (terminal.from Y) 1 K V (terminal.from _)
    (by simp) (by simp) v
  refine ⟨ι₀ ≫ M,?_,?_,?_⟩
  · change (ins X 1 ≫ j ≫ U.ι) ≫ ι₀ ≫ M = _
    rw [Category.assoc,Category.assoc,← ι₀_comp_assoc,m,← ι₀_comp_assoc,vj]
    rfl
  · change (ins X 0 ≫ j ≫ U.ι) ≫ ι₀ ≫ M = _
    rw [Category.assoc,Category.assoc,← ι₀_comp_assoc,m,← ι₀_comp_assoc,vj]
    rfl
  · change (k ≫ U.ι) ≫ ι₀ ≫ M = _
    rw [Category.assoc,← ι₀_comp_assoc,m,← ι₀_comp_assoc,vk]
    rfl
end LeftHorn

/- Split the long cube as the shorter cube times the indicator of membership of 1. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable {a b c : (Index ⦋k+2⦌)} {s t r : Flag ⦋k+2⦌ m}
variable (H : Horn.{v} k)
abbrev V (k : ℕ) := cube.{v} (n := ⦋k+2⦌) 1 (Fin.last (k+2))
abbrev W (k : ℕ) := cube.{v} (n := ⦋k+2⦌) 0 (Fin.last (k+2))
abbrev U (k : ℕ) := box.{v} (n := ⦋k+2⦌) 1 (Fin.last (k+2)) 1

def tailMap (k : ℕ) : W.{v} k ⟶ V k where
  app _ := ↾fun x => ⟨⟨fun j => insert 1 (x.down.val j ∩ Set.Ici 1),by
    refine ⟨fun _ _ l _ e => ?_,fun j => ⟨.inl rfl,.inr ⟨(x.down.property.2 j).2.1,
      (oneLast k).le⟩,?_⟩⟩
    · exact e.imp_right fun u => ⟨x.down.property.1 l u.1,u.2⟩
    · rintro i (e|e)
      · rw [e]; exact ⟨le_rfl,(oneLast k).le⟩
      exact ⟨e.2,Fin.le_last _⟩⟩⟩
  naturality := by intros; rfl

open Classical in
def bit (k : ℕ) : W.{v} k ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objMk ⟨fun j => if 1 ∈ x.down.val j then 1 else 0,by
    intro i j h
    dsimp only
    split
    · rename_i e; rw [ite_eq_left (x.down.property.1 h e)]
    · exact Fin.zero_le _⟩
  naturality := by intros; rfl

def splitMap (k : ℕ) := lift (tailMap.{v} k) (bit k)
def mergeMap (k : ℕ) : V.{v} k ⊗ Δ[1] ⟶ W k where
  app _ := ↾fun x => ⟨⟨fun j => {i | i = 0 ∨ (i = 1 ∧ stdSimplex.asOrderHom x.2 j = 1) ∨
    (1 < i ∧ i ∈ x.1.down.val j)},by
      constructor
      · rintro i j h t (e|⟨e,f⟩|⟨l,r⟩)
        · exact .inl e
        · exact .inr (.inl ⟨e,le_antisymm (Fin.le_last _) (f ▸ (stdSimplex.asOrderHom x.2).monotone h)⟩)
        · exact .inr (.inr ⟨l,x.1.down.property.1 h r⟩)
      · exact fun j => ⟨.inl rfl,.inr (.inr ⟨oneLast k,(x.1.down.property.2 j).2.1⟩),
          fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩⟩
  naturality := by intros; rfl

lemma trich (i : (Index ⦋k+2⦌)) : i = 0 ∨ i = 1 ∨ 1 < i := by
  by_cases e : 1 < i
  · exact .inr (.inr e)
  have l : i.val ≤ 1 := le_of_not_gt e
  exact (Nat.le_one_iff_eq_zero_or_eq_one.mp l).imp Fin.ext (fun z => .inl (Fin.ext z))

lemma mergeSplit (x : (W.{v} k).obj (op m)) :
    (mergeMap k).app _ ((splitMap k).app _ x) = x := by
  classical
  apply ULift.ext
  apply Subtype.ext
  funext j
  ext i
  change i = 0 ∨ (i = 1 ∧ (if 1 ∈ x.down.val j then (1 : Fin 2) else 0) = 1) ∨
    (1 < i ∧ (i = 1 ∨ i ∈ x.down.val j ∧ 1 ≤ i)) ↔ i ∈ x.down.val j
  rcases trich i with rfl|rfl|e
  · simp [(x.down.property.2 j).1]
  · simp
  simp [e,e.ne',e.le,(Fin.zero_lt_one.trans e).ne']

lemma splitJoin (h : Admissible 0 1 s) (g : Admissible 1 (Fin.last (k+2)) t) (w : Admissible 0 (Fin.last (k+2)) r)
    (e : ∀ j, r j = s j ∪ t j) :
    (splitMap.{v} k).app _ (elt w) = SSet.ι₁.app _ (elt g) := by
  classical
  apply Prod.ext
  · apply ULift.ext
    apply Subtype.ext
    funext j
    ext i
    change (i = 1 ∨ i ∈ r j ∧ 1 ≤ i) ↔ i ∈ t j
    rw [e]
    refine ⟨?_,fun l => .inr ⟨.inr l,((g.2 j).2.2 l).1⟩⟩
    rintro (rfl|⟨l|l,u⟩)
    · exact (g.2 j).1
    · rw [le_antisymm ((h.2 j).2.2 l).2 u]; exact (g.2 j).1
    exact l
  apply stdSimplex.ext
  intro j
  change (if 1 ∈ r j then (1 : Fin 2) else 0) = 1
  rw [ite_eq_left (show 1 ∈ r j by rw [e]; exact .inr (g.2 j).1)]

lemma mkPair (F : V k ⟶ SpaceAt H 1 (Fin.last (k+2))) (G : V k ⊗ Δ[1] ⟶ SpaceAt H 0 (Fin.last (k+2)))
    (u : Fits H F) (w : Fits H (splitMap k ≫ G))
    (j : SSet.ι₁ ≫ G ≫ (core (Mapping (O H 0) (O H (Fin.last (k+2))))).ι = F ≫ (core (Mapping (O H 1) (O H (Fin.last (k+2))))).ι ≫ (pre (jfun H)).app (O H (Fin.last (k+2)))) :
    ∃ p : Pair H, p.upper = F := by
  refine ⟨⟨F,splitMap k ≫ G,u,w,?_⟩,rfl⟩
  intro m s t r h g q e
  have eq : (G.app (op m) (SSet.ι₁.app _ (elt g))).val =
      ((pre (jfun H)).app (O H (Fin.last (k+2)))).app _ (F.app _ (elt g)).val :=
    congrArg (fun f : V k ⟶ Mapping (O H 0) (O H (Fin.last (k+2))) => f.app (op m) (elt.{v} g)) j
  let eval := fun x : (V k ⊗ Δ[1]).obj (op m) => (G.app _ x).val
  have v := (congrArg eval (splitJoin.{v} h g q e)).trans eq
  refine (congrArg (asFamily (O H 0) (O H (Fin.last (k+2))) m) v).trans ?_
  exact (preFam (jfun H) (F.app _ (elt g)).val).trans
    (congrArg (fun z => chain z (get H F (elt g))) (firstRead H h (seen h (.inl (oneLast k).ne))).symm)
end LeftHorn

/- The boundary of the shorter cube and the walls and bottom of the long cube. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable {a b c : (Index ⦋k+2⦌)} {s t r : Flag ⦋k+2⦌ m}
variable (H : Horn.{v} k)
def Side (s : Flag ⦋k+2⦌ m) := ∃ j, 1 < j ∧ j < (Fin.last (k+2)) ∧ ((∀ t, j ∈ s t) ∨ ∀ t, j ∉ s t)

lemma cutClass (h : Admissible a (Fin.last (k+2)) s) (d : Cut 0 a (Fin.last (k+2)) s) :
    Side s ∨ ∀ t, (1 : (Index ⦋k+2⦌)) ∉ s t := by
  have absent (j : (Index ⦋k+2⦌)) (nj : j ≠ 0) (e : ∀ t, j ∉ s t) :
      Side s ∨ ∀ t, (1 : (Index ⦋k+2⦌)) ∉ s t := by
    rcases trich j with rfl|rfl|l
    · contradiction
    · exact .inr e
    exact .inl ⟨j,l,lt_of_le_of_ne (Fin.le_last _) (fun u => e 0 (u.symm ▸ (h.2 0).2.1)),.inr e⟩
  by_cases z : d.j = (Fin.last (k+2))
  · obtain ⟨j,nj,e⟩ := d.left
    exact absent j nj (fun t u => e t ⟨u,by rw [z]; exact (h.2 t).2.2 u⟩)
  by_cases l : 1 < d.j
  · exact .inl ⟨_,l,lt_of_le_of_ne (Fin.le_last _) z,.inl d.mem⟩
  obtain ⟨j,nj,e⟩ := d.right
  have r : 1 ≤ j := show 0 < j from lt_of_le_of_ne (Fin.zero_le _) nj.symm
  exact absent j nj (fun t u => e t ⟨u,(le_of_not_gt l).trans r,Fin.le_last _⟩)

lemma sideCut (ha : a ≤ 1) (h : Admissible a (Fin.last (k+2)) s) (v : Side s) :
    Nonempty (Cut 0 a (Fin.last (k+2)) s) := by
  obtain ⟨j,l,r,w|w⟩ := v
  · exact ⟨⟨j,w,seen (part_ok h.1 (fun t => (h.2 t).1) w (ha.trans l.le)) (.inl r.ne),
      seen (part_ok h.1 w (fun t => (h.2 t).2.1) r.le) (.inr l)⟩⟩
  exact ⟨atStart h ⟨j,(Fin.zero_lt_one.trans l).ne',w⟩⟩

lemma knownSide : Known 1 (Fin.last (k+2)) 1 s ↔ Side s := by
  constructor
  · rintro ⟨j,l,r,w|⟨_,w⟩⟩
    · exact ⟨j,l,r,.inl w⟩
    · exact ⟨j,l,r,.inr w⟩
  rintro ⟨j,l,r,w|w⟩
  · exact ⟨j,l,r,.inl w⟩
  exact ⟨j,l,r,.inr ⟨l.ne',w⟩⟩

def bundle {X : SSet.{v}} (f : X ⟶ cube a b)
    (w : ∀ m (x : X.obj (op m)), Nonempty (Cut 0 a b (f.app _ x).down.val)) :
    X ⟶ SpaceAt H a b :=
  pack H (fun _ x => viaCut H (f.app _ x).down.property (w _ x).some)
    (fun _ _ => chainCore (visibleInv _ _ H _ _) (visibleInv _ _ H _ _)) (by
      intro m x l e
      have q := alongNat (big k) (pos k) H (f.app _ x).down.property (w _ x).some e
      suffices ∀ y : (cube.{v} a b).obj (op l), y = (cube a b).map e.op (f.app _ x) →
          ∀ d, viaCut H y.down.property d = (stdSimplex.map e ▷ _) ≫
            viaCut H (f.app _ x).down.property (w _ x).some from
        this _ (NatTrans.naturality_apply f _ _) _
      rintro _ rfl d
      exact q d)

lemma bundleGet {X : SSet.{v}} (f : X ⟶ cube a b) w (x : X.obj (op m))
    (d : Cut 0 a b (f.app _ x).down.val) :
    get H (bundle H f w) x = viaCut H (f.app _ x).down.property d :=
  (getPack H _ _ _ x).trans (alongEq _ _ H _ _ d)

def rim : (U k : SSet) ⟶ SpaceAt H 1 (Fin.last (k+2)) :=
  bundle H (U k).ι (fun _ x => sideCut le_rfl x.val.down.property (knownSide.mp x.property))

def wall (k : ℕ) : (U k : SSet.{v}) ⊗ Δ[1] ⟶ W k := ((U k).ι ▷ Δ[1]) ≫ mergeMap k

lemma wallCut (x : ((U k : SSet.{v}) ⊗ Δ[1]).obj (op m)) :
    Nonempty (Cut 0 0 (Fin.last (k+2)) ((wall k).app _ x).down.val) := by
  apply sideCut (Fin.zero_le _) ((wall k).app _ x).down.property
  obtain ⟨j,l,r,w|w⟩ := knownSide.mp x.1.property
  · exact ⟨j,l,r,.inl fun t => .inr (.inr ⟨l,w t⟩)⟩
  exact ⟨j,l,r,.inr fun t h => h.elim (Fin.zero_lt_one.trans l).ne'
    (fun q => q.elim (fun e => l.ne' e.1) (fun e => w t e.2))⟩

def walls := bundle H (wall k) (fun _ => wallCut)

def floorMap (k : ℕ) : V.{v} k ⟶ W k := SSet.ι₀ ≫ mergeMap k

lemma noOne (x : (V.{v} k).obj (op m)) : Visible 0 ((floorMap k).app _ x).down.val :=
  ⟨1,Fin.zero_lt_one.ne',fun _ e => e.elim Fin.zero_lt_one.ne'
    (fun q => q.elim (fun z => Fin.zero_lt_one.ne z.2) (fun z => lt_irrefl _ z.1))⟩

def baseMap := bundle H (floorMap k) (fun _ x => ⟨atStart ((floorMap k).app _ x).down.property (noOne x)⟩)

lemma baseWall : SSet.ι₀ ≫ walls H = (U k).ι ≫ baseMap H := by
  ext m x
  apply Subtype.ext
  apply (asFamily (O H 0) (O H (Fin.last (k+2))) m.unop).injective
  let d := (wallCut (SSet.ι₀.app m x)).some
  exact (bundleGet H (wall k) _ _ d).trans (bundleGet H (floorMap k) _ x.val d).symm
end LeftHorn

/- On the top of the walls the action agrees with precomposition along the first edge. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable {a b c : (Index ⦋k+2⦌)} {s t r : Flag ⦋k+2⦌ m}
variable (H : Horn.{v} k)
lemma chainAssoc {X Y Z T : SSet.{v}} (f : Family m X Y) (g : Family m Y Z) (h : Family m Z T) :
    chain (chain f g) h = chain f (chain g h) := rfl

lemma front (h : Admissible 1 (Fin.last (k+2)) s) (g : Admissible 0 (Fin.last (k+2)) t) (w : ∀ i, t i = insert 0 (s i))
    (d : Cut 0 1 (Fin.last (k+2)) s) (e : Cut 0 0 (Fin.last (k+2)) t) :
    viaCut H g e = chain (snd _ _ ≫ jfun H) (viaCut H h d) := by
  have le : 1 ≤ d.j := ((h.2 0).2.2 (d.mem 0)).1
  have right : part t d.j (Fin.last (k+2)) = part s d.j (Fin.last (k+2)) := by
    funext i
    ext x
    simp only [part,w,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_Icc]
    have : 0 < d.j := Fin.zero_lt_one.trans_le le
    grind
  have left (i) : part t 0 d.j i = ends 0 1 m i ∪ part s 1 d.j i := by
    ext x
    simp only [part,w,ends,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_Icc,
      Set.mem_union,Set.mem_singleton_iff]
    have a := (h.2 i).1
    have b : x ∈ s i → 1 ≤ x := fun u => ((h.2 i).2.2 u).1
    have z : (0 : (Index ⦋k+2⦌)) ≤ x := Fin.zero_le _
    grind
  have v : Visible 0 (part t 0 d.j) := by
    obtain ⟨i,n,z⟩ := d.left
    refine ⟨i,n,fun j q => ?_⟩
    rw [left] at q
    rcases q with (l|l)|l
    · exact n l
    · change i = 1 at l; subst i; exact z j ⟨(h.2 j).1,le_rfl,le⟩
    exact z j l
  let f : Cut 0 0 (Fin.last (k+2)) t := ⟨d.j,fun i => by rw [w]; exact .inr (d.mem i),v,right.symm ▸ d.right⟩
  have eq : read H (f.rhs g) f.right = read H (d.rhs h) d.right := by
    unfold read
    have aux : ∀ (r : Flag ⦋k+2⦌ m) (z : Admissible d.j (Fin.last (k+2)) r) (u : Visible 0 r),
        r = part s d.j (Fin.last (k+2)) → read H z u = read H (d.rhs h) d.right := by
      rintro _ _ _ rfl
      rfl
    exact aux _ _ _ right
  have l := visibleChain (big k) (pos k) H (ok (m := m) (a := 0) (b := 1) Fin.zero_lt_one.le)
    (d.lhs h) (f.lhs g) (seen (ok (m := m) (a := 0) (b := 1) Fin.zero_lt_one.le) (.inl (oneLast k).ne)) d.left f.left left
  refine (alongEq _ _ H g e f).trans ?_
  have v₀ := seen (ok (m := m) (a := 0) (b := 1) Fin.zero_lt_one.le) (.inl (oneLast k).ne)
  have ll := l.trans (congrArg (fun z => chain z (read H (d.lhs h) d.left))
    (firstRead H (ok Fin.zero_lt_one.le) v₀))
  exact (congrArg₂ chain ll eq).trans (chainAssoc _ _ _)

lemma wallTop :
    SSet.ι₁ ≫ walls H ≫ (core _).ι = rim H ≫ (core _).ι ≫ (pre (jfun H)).app (O H (Fin.last (k+2))) := by
  ext m x
  apply (asFamily (O H 0) (O H (Fin.last (k+2))) m.unop).injective
  let y := (wall k).app m (SSet.ι₁.app m x)
  let d := (sideCut le_rfl x.val.down.property (knownSide.mp x.property)).some
  let e := (wallCut (SSet.ι₁.app m x)).some
  have w (i) : y.down.val i = insert 0 (x.val.down.val i) := by
    ext j
    change j = 0 ∨ (j = 1 ∧ (1 : Fin 2) = 1) ∨ (1 < j ∧ j ∈ x.val.down.val i) ↔
      j = 0 ∨ j ∈ x.val.down.val i
    rcases trich j with rfl|rfl|l
    · simp
    · simp [(x.val.down.property.2 i).1]
    simp [l,l.ne']
  refine (bundleGet H (wall k) _ _ e).trans ((front H x.val.down.property y.down.property w d e).trans ?_)
  exact (congrArg (chain (snd _ _ ≫ jfun H)) (bundleGet H (U k).ι _ x d).symm).trans
    (preFam (jfun H) (rim H |>.app m x).val).symm

lemma upperFit (F : V k ⟶ SpaceAt H 1 (Fin.last (k+2))) (e : (U k).ι ≫ F = rim H) : Fits H F := by
  intro m s h d
  have u : Side s := (cutClass h d).resolve_right fun z => z 0 (h.2 0).1
  let x : (U k : SSet.{v}).obj (op m) := ⟨elt h,knownSide.mpr u⟩
  exact (congrArg (fun f => get H f x) e).trans (bundleGet H (U k).ι _ x d)

lemma lowerFit (G : V k ⊗ Δ[1] ⟶ SpaceAt H 0 (Fin.last (k+2)))
    (b : SSet.ι₀ ≫ G = baseMap H) (e : ((U k).ι ▷ Δ[1]) ≫ G = walls H) :
    Fits H (splitMap k ≫ G) := by
  intro m s h d
  let x := (splitMap.{v} k).app (op m) (elt h)
  have aux {X : SSet.{v}} (f : X ⟶ W k) (z : X.obj (op m)) (w)
      (q : f.app _ z = elt h) :
      get H (bundle H f w) z = viaCut H h d := by
    suffices ∀ y : (W.{v} k).obj (op m), f.app _ z = y → ∀ c,
        get H (bundle H f w) z = viaCut H y.down.property c from this _ q d
    rintro _ rfl c
    exact bundleGet H _ _ _ c
  rcases cutClass h d with ⟨i,l,r,w|w⟩|w
  · let z : ((U k : SSet.{v}) ⊗ Δ[1]).obj (op m) :=
      (⟨x.1,i,l,r,.inl fun j => .inr ⟨w j,l.le⟩⟩,x.2)
    exact (congrArg (fun f => get H f z) e).trans (aux (wall k) z _ (mergeSplit (elt h)))
  · let z : ((U k : SSet.{v}) ⊗ Δ[1]).obj (op m) :=
      (⟨x.1,i,l,r,.inr ⟨l.ne',fun j p => p.elim l.ne' (fun t => w j t.1)⟩⟩,x.2)
    exact (congrArg (fun f => get H f z) e).trans (aux (wall k) z _ (mergeSplit (elt h)))
  · classical
    have q : SSet.ι₀.app (op m) x.1 = x := by
      apply Prod.ext
      · rfl
      apply stdSimplex.ext
      intro j
      change (0 : Fin 2) = if 1 ∈ s j then 1 else 0
      rw [ite_eq_right (w j)]
    have v : (floorMap k).app _ x.1 = elt h :=
      (congrArg ((mergeMap k).app _) q).trans (mergeSplit _)
    exact (congrArg (fun z => get H G z) q.symm).trans
      ((congrArg (fun f => get H f x.1) b).trans (aux (floorMap k) x.1 _ v))
end LeftHorn

/- Fill the prism provisionally, lift its top relatively and correct it by a second prism. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable (H : Horn.{v} k)
open MotKan Limits MotYonedaFree.Transport
lemma solve (P : (O H 1 ⟶ O H (Fin.last (k+2))) → Prop) (lift : CoreLiftUpTo (jfun H) (O H (Fin.last (k+2))) P)
    (surj : Function.Surjective ((U.{v} k).ι.app (op ⦋0⦌)))
    (test : ∀ x : Vertex (U k : SSet), P (unname ((rim H).app _ x).val)) :
    ∃ t : Δ[k+2] ⟶ Categories.{v}, H = Λ[k+2,0].ι ≫ t := by
  have hD : (O H (Fin.last (k+2))).Quasicategory := (obj (n := ⦋k+2⦌) (big k) (pos k) H (Fin.last (k+2))).property
  have : (Mapping (O H 0) (O H (Fin.last (k+2)))).Quasicategory := exponentials.2 _ _
  have : (SpaceAt H 0 (Fin.last (k+2))).KanComplex := coreKan
  obtain ⟨K,h₀,hw,_⟩ := prism (U k) (terminal.from (SpaceAt H 0 (Fin.last (k+2)))) 0 (baseMap H) (walls H)
    (terminal.from _) (by simp) (by simp) (baseWall H)
  have eq : rim H ≫ (core _).ι ≫ (pre (jfun H)).app (O H (Fin.last (k+2))) =
      (U k).ι ≫ (SSet.ι₁ ≫ K) ≫ (core _).ι := by
    rw [← wallTop,← hw,Category.assoc,ι₁_comp_assoc,Category.assoc]
  obtain ⟨F,M,u,v,w,z⟩ := lift (U k).ι surj (rim H) (SSet.ι₁ ≫ K) test eq
  obtain ⟨G,b,d,e⟩ := moveEnd (U k) K M w (by rw [z])
  have j : SSet.ι₁ ≫ G ≫ (core _).ι = F ≫ (core _).ι ≫ (pre (jfun H)).app (O H (Fin.last (k+2))) := by
    rw [← Category.assoc,b,Category.assoc,v]
  obtain ⟨p,_⟩ := mkPair H F G (upperFit H F u) (lowerFit H G (d.trans h₀) (e.trans hw)) j
  exact ⟨_,fills H p⟩

lemma zeroChain {X Y Z : SSet.{v}} (f : Family ⦋0⦌ X Y) (g : Family ⦋0⦌ Y Z) :
    atZero (chain f g) = atZero f ≫ atZero g := rfl

lemma appendPath {H : Outer.{v} k} {a b c : Ix k} {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (l : Path H a b f) (r : Path H b c g) : Path H a c (f ≫ g) := by
  induction l with
  | single h w => exact .cons h w r
  | cons h w _ ih => rw [Category.assoc]; exact .cons h w (ih r)

section Paths
variable (J : Outer.{v} k) {i j : Ix k} {z : Flag ⦋k+3⦌ ⦋0⦌}

lemma onSide (e : i < j) (v : Visible 0 (ends (k := k+1) i j ⦋0⦌)) :
    Represents (side J e) (direct (k := k+1) J e.le v) := by
  exact rep (k := k+1) J e.le v (stdSimplex.objEquiv (stdSimplex.edge.{v+1} (k+3) i j e.le))
    rfl rfl (by rw [horn_obj_eq_univ _ 1 (by omega)]; trivial)

lemma pathRead {i j : Ix k} {z : Flag ⦋k+3⦌ ⦋0⦌} (e : i < j) (h : Admissible i j z) (v : Visible 0 z) :
    Path J i j (atZero (read (k := k+1) J h v)) := by
  by_cases w : ∃ l, i < l ∧ l < j ∧ l ∈ z 0
  · obtain ⟨l,u,r,t⟩ := w
    let d : Cut 0 i j z := ⟨l,fun a => Subsingleton.elim (0 : Fin 1) a ▸ t,
      partVisible v _ _,partVisible v _ _⟩
    have m := (alongVisible (big (k+1)) (pos (k+1)) J h v d).symm
    have eq := (congrArg atZero m).trans (zeroChain _ _)
    refine eq.symm ▸ ?_
    exact appendPath (pathRead u (d.lhs h) d.left) (pathRead r (d.rhs h) d.right)
  have eq : z = ends (k := k+1) i j ⦋0⦌ := by
    funext a
    ext x
    constructor
    · intro t
      obtain ⟨l,r⟩ := (h.2 a).2.2 t
      by_cases b : x = i
      · exact .inl b
      by_cases c : x = j
      · exact .inr c
      exact (w ⟨x,lt_of_le_of_ne l (Ne.symm b),lt_of_le_of_ne r c,
        Subsingleton.elim (α := Fin 1) a 0 ▸ t⟩).elim
    rintro (t|t)
    · rw [t]; exact (h.2 a).1
    change x = j at t; rw [t]; exact (h.2 a).2.1
  subst z
  exact .single e (onSide J e v)
termination_by j.val - i.val
decreasing_by all_goals change i.val < l.val at u; change l.val < j.val at r; omega
end Paths
end LeftHorn

/- Every boundary vertex represents a composite along an increasing path. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
open MotYonedaFree.Transport

lemma rimPath (J : Outer.{v} k) (x : Vertex (U (k+1) : SSet)) :
    Path J 1 (Fin.last (k+3)) (unname ((rim (k := k+1) J).app _ x).val) := by
  rw [getVertex]
  let h := x.val.down.property
  obtain ⟨j,l,r,w|⟨_,w⟩⟩ := x.property
  · let d : Cut 0 1 (Fin.last (k+3)) x.val.down.val := ⟨j,w,
      seen (k := k+1) (part_ok h.1 (fun t => (h.2 t).1) w l.le) (.inl r.ne),
      seen (k := k+1) (part_ok h.1 w (fun t => (h.2 t).2.1) r.le) (.inr l)⟩
    have eq := (congrArg atZero (bundleGet (k := k+1) J (U (k+1)).ι
      (fun _ y => sideCut le_rfl y.val.down.property (knownSide.mp y.property)) x d)).trans
        (zeroChain _ _)
    exact eq.symm ▸ appendPath (pathRead J l (d.lhs h) d.left) (pathRead J r (d.rhs h) d.right)
  · have v : Visible 0 x.val.down.val := ⟨j,(Fin.zero_lt_one.trans l).ne',w⟩
    have eq := (bundleGet (k := k+1) J (U (k+1)).ι
      (fun _ y => sideCut le_rfl y.val.down.property (knownSide.mp y.property)) x (atStart h v)).trans
        (alongVisible _ _ J h v _)
    exact (congrArg atZero eq).symm ▸ pathRead J (oneLast (k+1)) h v

lemma longVisible (k : ℕ) : Visible 0 (ends (k := k) 0 (Fin.last (k+2)) ⦋0⦌) :=
  ⟨1,Fin.zero_lt_one.ne',fun _ e => e.elim Fin.zero_lt_one.ne' (oneLast k).ne⟩

end LeftHorn
open LeftHorn

theorem higher : Expected.higher.{v} := by
  intro k A C D hD j P J hj hd lift test
  have first : Represents (side J (show (0 : Ix k) < 1 from Fin.zero_lt_one))
      (jfun (k := k+1) J) :=
    onSide J Fin.zero_lt_one (seen (k := k+1) (ok Fin.zero_lt_one.le) (.inl (oneLast _).ne))
  obtain ⟨ha,hc,hf⟩ := repUnique hj first
  have last : D = O (k := k+1) J (Fin.last (k+3)) :=
    hd.symm.trans (onSide J (pos (k+1)) (longVisible (k+1))).choose_spec.choose
  clear hd
  subst A C D
  have e := eq_of_heq hf
  subst j
  apply solve (k := k+1) J P lift
  · exact SeveralVariables.coversVertices (b := (2 : Index ⦋k+3⦌))
      (by change (1 : ℕ) < 2; decide) (by change 2 < k+3; omega)
  exact fun x => test _ (rimPath J x)

/- In dimension two the smaller cube is a point and its boundary is empty. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
open SSet.HomotopyCategory Pointwise
variable {X Y Z : SSet.{v}}
lemma vertexMem (z : Vertex X) : z ∈ (core X).obj _ := by
  intro e
  have eq : e = SimplexCategory.σ 0 := by ext j; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [eq]
  exact goodConstant _ _

def namedCore (f : X ⟶ Y) : Vertex (core (Mapping X Y) : SSet) := ⟨Named f,vertexMem _⟩

lemma pathCore [Y.Quasicategory] (f g : X ⟶ Y) (w : NaturallyEquivalent f g) :
    ∃ z : Δ[1] ⟶ (core (Mapping X Y) : SSet),
      z.app _ (stdSimplex.obj₀Equiv.symm 0) = namedCore f ∧
      z.app _ (stdSimplex.obj₀Equiv.symm 1) = namedCore g := by
  have : (Mapping X Y).Quasicategory := exponentials.2 _ _
  obtain ⟨u⟩ := w
  obtain ⟨e,r⟩ := representative u.hom
  have h : Good e.edge := (good_iff e).mpr (by rw [r]; exact ⟨⟨u.inv,u.hom_inv_id,u.inv_hom_id⟩⟩)
  let D := Mapping X Y
  have a : Good (D.δ 2 (D.σ 0 e.edge)) := by
    rw [show D.δ 2 (D.σ 0 e.edge) = D.σ 0 (D.δ 1 e.edge) from
      δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _]
    exact goodConstant _ _
  have b : D.δ 1 (D.σ 0 e.edge) = e.edge := δ_comp_σ_succ_apply 0 _
  have mem := triangleMem _ a (by rw [b]; exact h)
  have z : e.edge ∈ (core D).obj _ := by
    rw [← b]
    exact (core D).map (SimplexCategory.δ 1).op mem
  let y : (core D : SSet) _⦋1⦌ := ⟨_,z⟩
  refine ⟨SSet.yonedaEquiv.symm y,?_,?_⟩
  · rw [show stdSimplex.obj₀Equiv.symm (0 : Fin 2) =
        stdSimplex.objEquiv.{v}.symm (SimplexCategory.δ 1) by
          apply stdSimplex.ext; intro j; fin_cases j; rfl]
    exact Subtype.ext e.src_eq
  · rw [show stdSimplex.obj₀Equiv.symm (1 : Fin 2) =
        stdSimplex.objEquiv.{v}.symm (SimplexCategory.δ 0) by
          apply stdSimplex.ext; intro j; fin_cases j; rfl]
    exact Subtype.ext e.tgt_eq

lemma namedAt (f : X ⟶ Y) : atZero (asFamily X Y ⦋0⦌ (Named f)) = f := by
  change _ ≫ (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm (Named f)) = _
  rw [SSet.yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,uncurry_curry]
  rfl

lemma namedFam (f : X ⟶ Y) (x : Z.obj (op m)) :
    asFamily X Y m ((SSet.const (Named f)).app _ x) = snd _ _ ≫ f := by
  exact (asFamily_nat (Named f) (m.const ⦋0⦌ 0)).trans
    ((constFam _ _).trans (congrArg (snd _ _ ≫ ·) (namedAt f)))

lemma namedComp (j : X ⟶ Y) (f : Y ⟶ Z) :
    ((pre j).app Z).app _ (Named f) = Named (j ≫ f) := by
  apply (asFamily _ _ ⦋0⦌).injective
  rw [preFam]
  have eq {A B : SSet.{v}} (g : A ⟶ B) :
      asFamily A B ⦋0⦌ (Named g) = snd _ _ ≫ g := by
    change (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm (Named g)) = _
    rw [SSet.yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,uncurry_curry]
    rfl
  rw [eq f,eq (j ≫ f)]
  rfl

lemma noRim (x : (U 0 : SSet.{v}).obj (op m)) : False := by
  obtain ⟨j,l,r,_⟩ := x.property
  change 1 < j.val at l
  change j.val < 2 at r
  omega

variable (J : Horn.{v} 0)
def qfun := direct J (pos 0).le (longVisible 0)

lemma baseZero : baseMap J = SSet.const (namedCore (qfun J)) := by
  ext m x
  apply Subtype.ext
  apply (asFamily (O J 0) (O J 2) m.unop).injective
  let y := (floorMap 0).app m x
  let h := y.down.property
  let v := noOne x
  have w (i) : y.down.val i = {0,Fin.last 2} := by
    ext j
    constructor
    · intro e
      rcases trich (k := 0) j with rfl|rfl|z
      · exact .inl rfl
      · exact (e.elim Fin.zero_lt_one.ne' (fun q => q.elim (fun z => Fin.zero_lt_one.ne z.2)
          (fun z => lt_irrefl _ z.1)) : False).elim
      exact .inr (Fin.ext (show j.val = 2 by
        have : j.val < 3 := j.isLt
        change 1 < j.val at z
        omega))
    rintro (e|e)
    · rw [e]; exact (h.2 i).1
    change j = Fin.last 2 at e; rw [e]; exact (h.2 i).2.1
  refine (bundleGet J (floorMap 0) _ x (atStart h v)).trans ?_
  exact (alongVisible _ _ J h v _).trans ((directRead J (pos 0).le (longVisible 0) w h v).trans
    (namedFam _ x).symm)
end LeftHorn

/- Use the specified natural equivalence as the entire long action. -/
namespace LeftHorn
variable {k : ℕ} {m l : SimplexCategory}
variable (J : Horn.{v} 0)

lemma trianglePair (f : O J 1 ⟶ O J (Fin.last 2))
    (w : NaturallyEquivalent (qfun J) (jfun J ≫ f)) :
    ∃ p : Pair J, p.upper = SSet.const (namedCore f) := by
  have : (O J (Fin.last 2)).Quasicategory :=
    (obj (n := ⦋2⦌) (big 0) (pos 0) J (Fin.last 2)).property
  obtain ⟨z,l,r⟩ := pathCore _ _ w
  let G : V 0 ⊗ Δ[1] ⟶ SpaceAt J 0 (Fin.last 2) := snd _ _ ≫ z
  have b : SSet.ι₀ ≫ G = baseMap J := by
    rw [baseZero]
    change SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ z = _
    rw [const_comp,l]
  have t : SSet.ι₁ ≫ G = SSet.const (namedCore (jfun J ≫ f)) := by
    change SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ z = _
    rw [const_comp,r]
  apply mkPair J _ G
  · apply upperFit
    ext m x
    exact (noRim x).elim
  · apply lowerFit J G b
    ext m x
    exact (noRim x.1).elim
  rw [← Category.assoc,t,const_comp,const_comp]
  exact congrArg (fun z => SSet.const (X := V 0) z) (namedComp (jfun J) f).symm

lemma finalEdge (p : Pair J) (f : O J 1 ⟶ O J (Fin.last 2))
    (e : p.upper = SSet.const (namedCore f)) :
    Represents ((cell J p).restrict (SimplexCategory.δ 0)) f := by
  have eq : useMap J p 1 (Fin.last 2) = SSet.const (namedCore f) :=
    (eq_of_heq ((select J p 1 (Fin.last 2)).choose_spec.2.1 rfl rfl)).trans e
  refine ⟨rfl,rfl,?_⟩
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  let h : Admissible (n := ⦋1⦌) (m := ⦋0⦌) 0 1 (fun _ => Set.univ) :=
    ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
      ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  let x : Vertex (V.{v} 0) := elt (admissible_image (SimplexCategory.δ 0) h)
  change atZero (get J (useMap J p 1 (Fin.last 2)) x) = f
  rw [eq]
  have v : (SSet.const (namedCore f)).app _ x = namedCore f := by
    have u : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
    change (SpaceAt J 1 (Fin.last 2)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [u,op_id,(SpaceAt J 1 (Fin.last 2)).map_id]
    rfl
  unfold get
  rw [v]
  exact namedAt f

end LeftHorn
open LeftHorn

theorem triangle : Expected.triangle.{v} := by
  intro A C D j q f H hj hq w
  have first := rep (k := 0) H (a := 0) (b := 1) Fin.zero_lt_one.le
    (seen (ok Fin.zero_lt_one.le) (.inl (oneLast 0).ne)) (SimplexCategory.δ 2)
    rfl rfl ((objEquiv_symm_δ_mem_horn_iff 2 0).mpr (by decide))
  have last := rep (k := 0) H (pos 0).le (longVisible 0) (SimplexCategory.δ 1)
    rfl rfl ((objEquiv_symm_δ_mem_horn_iff 1 0).mpr (by decide))
  obtain ⟨ha,hc,ej⟩ := repUnique hj first
  obtain ⟨_,hd,eq⟩ := repUnique hq last
  subst A C D
  have j' := eq_of_heq ej
  have q' := eq_of_heq eq
  subst j q
  obtain ⟨p,e⟩ := trianglePair H f w
  refine ⟨_,LeftHorn.fills H p,?_⟩
  rw [Equiv.apply_symm_apply]
  exact finalEdge H p f e

end GeoVolumeTwo.MotExtensionStrongRestriction.CategoryHorn
