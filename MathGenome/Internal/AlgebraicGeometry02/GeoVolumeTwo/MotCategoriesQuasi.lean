import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpaces
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCategoriesQuasi
open Mot MotMappingCore.Pointwise SSet.HomotopyCategory
variable {C A B T : SSet.{u}}

/- The maximal groupoid, with the horn argument adapted from the parent draft. -/
def core (C : SSet.{u}) : C.Subcomplex where
  obj n := { x | ∀ a : ⦋1⦌ ⟶ n.unop,
    Good (C.map a.op x) }
  map := by
    intro n m f x hx a
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hx (a ≫ f.unop)
lemma coreEdge (x : (core C).toSSet _⦋1⦌) : Good x.val := by
  have h := x.property (𝟙 ⦋1⦌)
  change Good (C.map (𝟙 _) x.val) at h
  simpa using h

def toCore (f : A ⟶ C) (h : ∀ a : A _⦋1⦌, Good (f.app _ a)) : A ⟶ (core C).toSSet where
  app n := ↾fun x => ⟨f.app n x, by
    intro a
    rw [← NatTrans.naturality_apply]
    exact h _⟩
  naturality := by
    intro n m a
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply f a x

lemma goodComposite (t : C _⦋2⦌) (h : Good (C.δ 2 t)) (k : Good (C.δ 0 t)) :
    Good (C.δ 1 t) := by
  let a := Edge.mk' (C.δ 2 t)
  let b := Edge.mk (C.δ 0 t) (x₀ := C.δ 0 (C.δ 2 t)) (x₁ := C.δ 0 (C.δ 0 t))
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm rfl
  let c := Edge.mk (C.δ 1 t) (x₀ := C.δ 1 (C.δ 2 t)) (x₁ := C.δ 0 (C.δ 0 t))
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).symm
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) t)
  have : IsIso (homMk a) := h
  have : IsIso (homMk b) := (good_iff b).mp k
  apply (good_iff c).mpr
  rw [← homMk_comp_homMk (show a.CompStruct b c from .mk t rfl rfl rfl)]
  infer_instance

lemma triangleCore (t : C _⦋2⦌) (h : ∀ i, Good (C.δ i t)) :
    t ∈ (core C).obj (op ⦋2⦌) := by
  intro a
  have alt : (∃ i : Fin 3, a = SimplexCategory.δ i) ∨
      ∃ b : ⦋0⦌ ⟶ ⦋2⦌, a = SimplexCategory.σ 0 ≫ b := by
    let i := a.toOrderHom 0
    let j := a.toOrderHom 1
    have le : i ≤ j := a.toOrderHom.monotone (by decide)
    have e : a = stdSimplex.objEquiv (stdSimplex.edge.{0} 2 i j le) := by
      ext x
      fin_cases x <;> rfl
    rw [e]
    clear e
    clear_value i j
    fin_cases i <;> fin_cases j
    · refine Or.inr ⟨SimplexCategory.const _ _ 0, ?_⟩
      ext k; fin_cases k <;> rfl
    · refine Or.inl ⟨2, ?_⟩
      ext k; fin_cases k <;> rfl
    · refine Or.inl ⟨1, ?_⟩
      ext k; fin_cases k <;> rfl
    · exfalso; revert le; decide
    · refine Or.inr ⟨SimplexCategory.const _ _ 1, ?_⟩
      ext k; fin_cases k <;> rfl
    · refine Or.inl ⟨0, ?_⟩
      ext k; fin_cases k <;> rfl
    · exfalso; revert le; decide
    · exfalso; revert le; decide
    · refine Or.inr ⟨SimplexCategory.const _ _ 2, ?_⟩
      ext k; fin_cases k <;> rfl
  rcases alt with ⟨i,rfl⟩ | ⟨b,rfl⟩
  · exact h i
  · rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    exact goodConstant _ _

lemma coreAllGood [C.Quasicategory] : AllGood (core C).toSSet := by
  apply all_of_split
  intro x
  let e := Edge.mk' x.val
  have : IsIso (homMk e) := coreEdge x
  have inv_good : IsIso (inv (homMk e)) := inferInstance
  obtain ⟨a,ha⟩ := representative (inv (homMk e))
  obtain ⟨s⟩ := triangle e a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  refine ⟨⟨s.simplex,triangleCore _ ?_⟩,Subtype.ext s.d₂,Subtype.ext s.d₁⟩
  intro i
  fin_cases i
  · change Good (C.δ 0 s.simplex)
    erw [s.d₀]
    apply (good_iff a).mpr
    rw [ha]
    exact inv_good
  · exact s.d₁.symm ▸ goodConstant C (C.δ 1 x.val)
  · exact s.d₂.symm ▸ coreEdge x

lemma hornGood {n : ℕ} {i : Fin (n+3)} (H : (Λ[n+2,i] : SSet.{u}) ⟶ (core C).toSSet)
    (f : Δ[n+2] ⟶ C) (w : H ≫ (core C).ι = Λ[n+2,i].ι ≫ f)
    (x : (Λ[n+2,i] : SSet.{u}) _⦋1⦌) : Good (f.app _ x.val) := by
  have e : (H.app _ x).val = f.app _ x.val :=
    congrArg (fun p : (Λ[n+2,i] : SSet.{u}) ⟶ C => p.app _ x) w
  rw [← e]
  exact coreEdge _

lemma coreQuasi [C.Quasicategory] : (core C).toSSet.Quasicategory where
  hornFilling' n i H hi hl := by
    obtain ⟨f,w⟩ := Quasicategory.hornFilling hi hl (H ≫ (core C).ι)
    have good : ∀ x : Δ[n+2] _⦋1⦌, Good (f.app _ x) := by
      cases n with
      | zero =>
        have : i = 1 := by revert hi hl; fin_cases i <;> decide
        subst i
        obtain ⟨t,rfl⟩ := SSet.yonedaEquiv.symm.surjective f
        have hg : ∀ j : Fin 3, j ≠ 1 → Good (C.δ j t) := by
          intro j hj
          have e := congrArg (fun p => horn.ι 1 j hj ≫ p) w
          rw [← Category.assoc,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm] at e
          have v := congrArg SSet.yonedaEquiv e
          rw [Equiv.apply_symm_apply] at v
          rw [← v,SSet.yonedaEquiv_comp]
          exact coreEdge _
        have ht := triangleCore t (fun j => by
          by_cases h : j = 1
          · subst j; exact goodComposite t (hg 2 (by decide)) (hg 0 (by decide))
          exact hg j h)
        intro x
        exact ht (stdSimplex.objEquiv x)
      | succ n =>
        intro x
        let a := stdSimplex.objEquiv x
        let y := horn.edge₃.{u} (n+3) i (a.toOrderHom 0) (a.toOrderHom 1)
          (a.toOrderHom.monotone (by decide)) (by omega)
        have e : x = y.val := by
          apply stdSimplex.objEquiv.injective
          ext k
          fin_cases k <;> rfl
        rw [e]
        exact hornGood H f w y
    refine ⟨toCore f good,?_⟩
    ext m x
    apply Subtype.ext
    exact congrArg (fun p : (Λ[n+2,i] : SSet.{u}) ⟶ C => p.app m x) w

theorem coreKan [C.Quasicategory] : (core C).toSSet.KanComplex := by
  have := coreQuasi (C := C)
  exact kanOfGood coreAllGood

/-- Evaluation on a constant edge commutes with transposition. -/
lemma evalParam (q : T ⟶ Mapping A C) (z : T _⦋1⦌) (x : Vertex A) :
    (MappingCore.evaluate C x).app _ (q.app _ z) =
    (uncurry q).app _ (A.σ 0 x,z) := by
  have e := uncurry_natural_left q (𝟙 (Mapping A C))
  rw [Category.comp_id] at e
  rw [e]
  have d : (SSet.const (X := T) x).app _ z = A.σ 0 x :=
    congrArg (fun b : ⦋1⦌ ⟶ ⦋0⦌ => A.map b.op x) (Subsingleton.elim _ _)
  rw [← d]
  rfl

open MotMappingCore.LongHom (cube box extension Supplied Visible Cut hasCut singletonFlag part part_ok part_join shortVisible parts_of_union Fixes Missing inHorn missConst fix_image adapted supplied_visible coverRange)
variable {n m : SimplexCategory} {a b c i : Index n} {s : Flag n m}

/-- Extend over the missing face inside the core of the exponential. -/
lemma extendCore [B.Quasicategory] (ha : a < i) (hb : i < b)
    (p : (box a b i : SSet) ⊗ A ⟶ B)
    (hp : ∀ (z : (box a b i : SSet) _⦋1⦌) (x : Vertex A), Good (p.app _ (z,A.σ 0 x))) :
    ∃ q : cube a b ⊗ A ⟶ B, ((box a b i).ι ▷ A) ≫ q = p ∧
      ∀ (z : (cube a b) _⦋1⦌) (x : Vertex A), Good (q.app _ (z,A.σ 0 x)) := by
  let f := curry ((β_ _ _).hom ≫ p)
  have hf : ∀ z, Good (f.app (op ⦋1⦌) z) := by
    intro z
    apply detect
    intro x
    rw [evalParam,show uncurry f = _ from uncurry_curry _]
    exact hp z x
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 A B
  have : (core (Mapping A B)).toSSet.KanComplex := coreKan
  obtain ⟨g,hg⟩ := extension ha hb (toCore f hf)
  let r := g ≫ (core (Mapping A B)).ι
  refine ⟨(β_ _ _).hom ≫ uncurry r,?_,?_⟩
  · have h : (box a b i).ι ≫ r = f := by
      unfold r
      rw [← Category.assoc,hg]
      rfl
    have w := congrArg uncurry h
    unfold f at w
    rw [uncurry_natural_left,uncurry_curry] at w
    exact congrArg ((β_ _ _).hom ≫ ·) w
  · intro z x
    change Good ((uncurry r).app _ (A.σ 0 x,z))
    rw [← evalParam]
    exact good_map _ (coreEdge (g.app _ z))

/-- Along a parameter edge, evaluation also takes a varying invertible
input to an invertible output, by factoring the diagonal of the square. -/
lemma runGood (f : Family ⦋1⦌ A B) (hf : CoreFamily f) (y : A _⦋1⦌) (hy : Good y) :
    Good (run f y) := by
  let x : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.{u}.symm (𝟙 _)
  let t : (Δ[1] ⊗ A) _⦋2⦌ := (Δ[1].σ 1 x,A.σ 0 y)
  have d : (Δ[1] ⊗ A).δ 1 t = (x,y) :=
    Prod.ext (δ_comp_σ_self_apply 1 x) (δ_comp_σ_succ_apply 0 y)
  change Good (f.app _ (x,y))
  have nat (j : Fin 3) : f.app _ ((Δ[1] ⊗ A).δ j t) = B.δ j (f.app _ t) :=
    NatTrans.naturality_apply f (SimplexCategory.δ j).op t
  rw [← d,nat]
  apply goodComposite
  · rw [← nat]
    have e : (Δ[1] ⊗ A).δ 2 t = (x,A.σ 0 (A.δ 1 y)) :=
      Prod.ext (δ_comp_σ_succ_apply 1 x) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y)
    rw [e]
    exact hf (𝟙 _) _
  · rw [← nat]
    let g : A ⟶ Δ[1] ⊗ A := CartesianMonoidalCategory.lift (SSet.const (Δ[1].δ 0 x)) (𝟙 A)
    have e : (Δ[1] ⊗ A).δ 0 t = g.app _ y := by
      refine Prod.ext ?_ (δ_comp_σ_self_apply 0 y)
      exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) x).trans
        (congrArg (fun p : ⦋1⦌ ⟶ ⦋0⦌ => Δ[1].map p.op (Δ[1].δ 0 x)) (Subsingleton.elim _ _))
    rw [e]
    exact good_map (g ≫ f) hy

/- Adapt the row construction of MotMappingCore.LongHom to quasicategories.
The same invariant works both on visible flags and after cutting a flag. -/
structure Rows (n : SimplexCategory)
    (D : ∀ {m}, Index n → Index n → Flag n m → Prop) where
  ob : Index n → InfinityCategory.{u}
  act : ∀ a b m (s : Flag n m), Admissible a b s → D a b s →
    (ob a).val.obj (op m) → (ob b).val.obj (op m)
  nat : ∀ a b m s h k (l : SimplexCategory) (f : l ⟶ m)
    (h' : Admissible a b (s ∘ f.toOrderHom)) (k' : D a b (s ∘ f.toOrderHom)) x,
    act a b l _ h' k' ((ob a).val.map f.op x) = (ob b).val.map f.op (act a b m s h k x)
  unit : ∀ a m s h k x, act a a m s h k x = x
  comp : ∀ a b c m s t r h g d u v w, (∀ j, r j = s j ∪ t j) →
    ∀ x, act a c m r d w x = act b c m t g v (act a b m s h u x)
  good : ∀ a b s h k x, Good x → Good (act a b ⦋1⦌ s h k x)

abbrev Panel (i : Index n) := Rows n (fun _ _ s => Visible i s)
abbrev ClosedPanel (i : Index n) := Rows n (fun a b s => Supplied i a b s)

variable (hi : 0 < i) (hl : i < Fin.last n.len) (P : ClosedPanel.{u} i)

include hi hl in
lemma actionMap (a b : Index n) :
    ∃ q : cube a b ⊗ (P.ob a).val ⟶ (P.ob b).val,
      (∀ (z : (cube a b) _⦋1⦌) (x : Vertex (P.ob a).val),
        Good (q.app _ (z,(P.ob a).val.σ 0 x))) ∧
      ∀ m (s : Flag n m) (h : Admissible a b s) k x,
        q.app (op m) (⟨⟨s,h⟩⟩,x) = P.act a b m s h k x := by
  have : (P.ob b).val.Quasicategory := (P.ob b).property
  by_cases e : a ≠ 0 ∨ b ≠ Fin.last n.len
  · have k {m} (s : Flag n m) : Supplied i a b s :=
      e.elim Or.inl (fun h => Or.inr (Or.inl h))
    let p : cube a b ⊗ (P.ob a).val ⟶ (P.ob b).val :=
      { app := fun m => ↾fun z =>
          P.act a b m.unop z.1.down.val z.1.down.property (k _) z.2
        naturality := by
          intro m l f
          ext z
          exact P.nat _ _ _ _ z.1.down.property (k _) _ f.unop
            ((cube.{u} a b).map f z.1).down.property (k _) z.2 }
    exact ⟨p,fun z x => P.good a b _ z.down.property (k _) _ (goodConstant _ x),
      fun _ _ _ _ _ => rfl⟩
  push Not at e
  have ha : a < i := e.1.symm ▸ hi
  have hb : i < b := e.2.symm ▸ hl
  let k {l} (z : (box.{u} a b i : SSet).obj l) : Supplied i a b z.val.down.val :=
    .inr (.inr z.property)
  let p : (box a b i : SSet) ⊗ (P.ob a).val ⟶ (P.ob b).val :=
    { app := fun l => ↾fun z =>
        P.act a b l.unop _ z.1.val.down.property (k z.1) z.2
      naturality := by
        intro l r f
        ext z
        exact P.nat _ _ _ _ z.1.val.down.property (k z.1) _ f.unop
          ((cube a b).map f z.1.val).down.property (k ((box a b i : SSet).map f z.1)) z.2 }
  obtain ⟨q,hq,g⟩ := extendCore ha hb p
    (fun z x => P.good a b _ z.val.down.property (k z) _ (goodConstant _ x))
  refine ⟨q,g,?_⟩
  intro l s h w x
  have known := w.resolve_left (not_not.mpr e.1) |>.resolve_left (not_not.mpr e.2)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hq (op l))
    (show ((box a b i : SSet) ⊗ (P.ob a).val).obj (op l) from (⟨⟨⟨s,h⟩⟩,known⟩,x))

include hi hl in
lemma realizePanel :
    ∃ q : ∀ a b m (s : Flag n m), Admissible a b s → Family m (P.ob a).val (P.ob b).val,
      (∀ a b m s h k x, run (q a b m s h) x = P.act a b m s h k x) ∧
      ∃ X : CoherentSimplex Quasicategory.{u} true n, X.ob = P.ob ∧ HEq X.act q := by
  choose p gp rp using actionMap hi hl P
  let flag := fun (a b : Index n) (m : SimplexCategory) (s : Flag n m) (h : Admissible a b s) =>
    SSet.yonedaEquiv.symm (show (cube.{u} a b).obj (op m) from ⟨⟨s,h⟩⟩)
  let q := fun a b m s h => (flag a b m s h ▷ (P.ob a).val) ≫ p a b
  have hr : ∀ a b m s h k x, run (q a b m s h) x = P.act a b m s h k x := rp
  have gq : ∀ a b m s h, CoreFamily (q a b m s h) :=
    fun a b m s h e x => gp a b ((flag a b m s h).app _ (stdSimplex.objEquiv.symm e)) x
  have unit (a : Index n) m s h x : run (q a a m s h) x = x := by
    have k : Supplied i a a s := by
      by_cases e : a = 0
      · exact Or.inr (Or.inl (e ▸ (hi.trans hl).ne))
      exact Or.inl e
    rw [hr _ _ _ _ _ k,P.unit]
  refine ⟨q,hr,⟨P.ob,q,fun a b m s h _ => gq a b m s h,fun _ _ _ _ _ _ _ _ => rfl,
    fun a m s h _ => unit a m s h,?_⟩,rfl,HEq.rfl⟩
  intro a b c m s t r h g d e x
  by_cases u : a = b
  · subst b
    have er : r = t := by
      funext j
      rw [e j,singletonFlag h j,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    rw [unit]
  by_cases v : b = c
  · subst c
    have er : r = s := by
      funext j
      rw [e j,singletonFlag g j,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    rw [unit]
  have l := lt_of_le_of_ne (((h.2 0).2.2 (h.2 0).1).2) u
  have w := lt_of_le_of_ne (((g.2 0).2.2 (g.2 0).1).2) v
  have ks : Supplied i a b s := .inr (.inl (w.trans_le (Fin.le_last _)).ne)
  have kt : Supplied i b c t := .inl (lt_of_le_of_lt (Fin.zero_le _) l).ne'
  have kr : Supplied i a c r := .inr (.inr ⟨b,l,w,.inl (fun j => by
    rw [e j]; exact Or.inl (h.2 j).2.1)⟩)
  rw [hr _ _ _ _ _ kr,hr _ _ _ _ _ ks,hr _ _ _ _ _ kt]
  exact P.comp _ _ _ _ _ _ _ _ _ _ _ _ _ e x

variable (F : Panel.{u} i)

/- The cut formulas are those of LongHom, now on the underlying rows of
quasicategories. The flag combinatorics is independent of the target. -/
def via (h : Admissible a b s) (d : Cut i a b s) (x : (F.ob a).val.obj (Opposite.op m)) :=
  F.act d.j b _ _ (d.rhs h) d.right (F.act a d.j _ _ (d.lhs h) d.left x)

lemma via_le (h : Admissible a b s) (d e : Cut i a b s) (l : d.j ≤ e.j) x :
    via F h d x = via F h e x := by
  have w : Visible i (part s d.j e.j) := by
    obtain ⟨j,u,v⟩ := e.left
    exact ⟨j,u,fun t z => v t ⟨z.1,((h.2 0).2.2 (d.mem 0)).1.trans z.2.1,z.2.2⟩⟩
  have mid := part_ok h.1 d.mem e.mem l
  unfold via
  rw [F.comp _ _ _ _ _ _ _ mid (e.rhs h) (d.rhs h) w e.right d.right
        (part_join s l ((h.2 0).2.2 (e.mem 0)).2),
      F.comp _ _ _ _ _ _ _ (d.lhs h) mid (e.lhs h) d.left w e.left
        (part_join s ((h.2 0).2.2 (d.mem 0)).1 l)]

lemma via_eq (h : Admissible a b s) (d e : Cut i a b s) x : via F h d x = via F h e x :=
  (le_total d.j e.j).elim (fun l => via_le F h d e l x) (fun l => (via_le F h e d l x).symm)

lemma via_visible (h : Admissible a b s) (v : Visible i s) (d : Cut i a b s) x :
    via F h d x = F.act a b m s h v x := by
  apply Eq.symm
  apply F.comp
  intro t
  rw [← part_join s ((h.2 0).2.2 (d.mem 0)).1 ((h.2 0).2.2 (d.mem 0)).2]
  exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm

lemma via_nat (h : Admissible a b s) (d : Cut i a b s) {l : SimplexCategory} (f : l ⟶ m)
    (h' : Admissible a b (s ∘ f.toOrderHom)) (e : Cut i a b (s ∘ f.toOrderHom)) x :
    via F h' e ((F.ob a).val.map f.op x) = (F.ob b).val.map f.op (via F h d x) := by
  rw [via_eq F h' e (d.restrict f)]
  unfold via
  rw [← F.nat _ _ _ _ (d.rhs h) d.right _ f ((d.restrict f).rhs h') (d.restrict f).right,
      ← F.nat _ _ _ _ (d.lhs h) d.left _ f ((d.restrict f).lhs h') (d.restrict f).left]
  rfl

include hi hl in
lemma via_unit (h : Admissible a a s) (d : Cut i a a s) x : via F h d x = x := by
  have v := shortVisible hi hl h (or_iff_not_imp_left.mpr (by
    intro e
    rw [not_not.mp e]
    exact (hi.trans hl).ne))
  rw [via_visible F h v,F.unit]

include hi hl in
lemma via_comp {t r : Flag n m} (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (u : Cut i a b s) (v : Cut i b c t) (w : Cut i a c r)
    (e : ∀ j, r j = s j ∪ t j) x :
    via F d w x = via F g v (via F h u x) := by
  by_cases l : a = b
  · subst b
    have er : r = t := by
      funext j
      rw [e j,singletonFlag h j,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    rw [via_unit hi hl F h,via_eq F d w v]
  by_cases z : b = c
  · subst c
    have er : r = s := by
      funext j
      rw [e j,singletonFlag g j,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    rw [via_unit hi hl F g,via_eq F d w u]
  have lab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
  have lbc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 z
  obtain ⟨ls,rt⟩ := parts_of_union h g e
  subst s t
  have vs := shortVisible hi hl h (.inr (lbc.trans_le (Fin.le_last _)).ne)
  have vt := shortVisible hi hl g (.inl (lt_of_le_of_lt (Fin.zero_le _) lab).ne')
  let cut : Cut i a c r := ⟨b,fun j => ((h.2 j).2.1).1,vs,vt⟩
  rw [via_eq F d w cut,via_visible F h vs,via_visible F g vt]
  rfl

include hi hl in
def closePanel : ClosedPanel i where
  ob := F.ob
  act _ _ _ _ h k := via F h (hasCut hi hl h k).some
  nat _ _ _ _ _ _ _ _ _ _ _ := via_nat F _ _ _ _ _ _
  unit _ _ _ _ _ _ := via_unit hi hl F _ _ _
  comp _ _ _ _ _ _ _ _ _ _ _ _ _ e x := via_comp hi hl F _ _ _ _ _ _ e x
  good _ _ _ h k x hx := by
    let d := (hasCut hi hl h k).some
    exact F.good _ _ _ (d.rhs h) d.right _ (F.good _ _ _ (d.lhs h) d.left x hx)

abbrev Diagram (n : SimplexCategory) := CoherentSimplex Quasicategory.{u} true n
abbrev Boundary (i : Index n) := (horn n.len i : SSet) ⟶ Categories.{u}
variable (H : Boundary.{u} i)

/-- Pulling the horn back along an endomorphism missing a face gives
a diagram on the original ordinal. -/
def chart (r : n ⟶ n) (d : Missing i r) : Diagram.{u} n := H.app _ (inHorn r d)

lemma chartFixed {p r : n ⟶ n} (e : Missing i p) (d : Missing i r) (w : p ≫ r = p) :
    chart H p e = (chart H r d).restrict p := by
  have eq : (horn n.len i : SSet.{u+1}).map p.op (inHorn r d) = inHorn p e := by
    apply Subtype.ext
    exact congrArg stdSimplex.objEquiv.symm w
  exact (congrArg (H.app _) eq.symm).trans (NatTrans.naturality_apply H p.op _)

include hi hl in
def objAt (a : Index n) : InfinityCategory.{u} := (chart H _ (missConst hi hl a)).ob a

include hi hl in
lemma objChart {r : n ⟶ n} (d : Missing i r) (a : Index n) (w : r.toOrderHom a = a) :
    objAt hi hl H a = (chart H r d).ob a := by
  have e : n.const n a ≫ r = n.const n a := by
    ext : 2
    exact funext fun _ => w
  exact congrArg (fun X => X.ob a) (chartFixed H (missConst hi hl a) d e)

abbrev Action (X Y : InfinityCategory.{u}) (m : SimplexCategory) :=
  X.val.obj (op m) → Y.val.obj (op m)

def evaluateFlag (X : Diagram.{u} n) (h : Admissible a b s) :
    Action (X.ob a) (X.ob b) m := run (X.act _ _ _ _ h)

lemma fixedAction (X : Diagram.{u} n) (h : Admissible a b s) {p : n ⟶ n} (f : Fixes p s) :
    HEq (evaluateFlag (X.restrict p) h) (evaluateFlag X h) := by
  have aux {j k : Index n} {t : Flag n m} (g : Admissible j k t)
      (ej : j = a) (ek : k = b) (et : t = s) :
      HEq (evaluateFlag X g) (evaluateFlag X h) := by subst_vars; rfl
  exact aux (admissible_image p h) (f 0 _ (h.2 0).1) (f 0 _ (h.2 0).2.1) (fix_image f)

include hi hl in
lemma glueAction (h : Admissible a b s) (v : Visible i s) :
    ∃ g : Action (objAt hi hl H a) (objAt hi hl H b) m,
      ∀ r (d : Missing i r), Fixes r s → HEq g (evaluateFlag (chart H r d) h) := by
  obtain ⟨p,e,f,w⟩ := adapted h v
  have eq : Action (objAt hi hl H a) (objAt hi hl H b) m =
      Action ((chart H p e).ob a) ((chart H p e).ob b) m := by
    rw [objChart hi hl H e a (f 0 _ (h.2 0).1),objChart hi hl H e b (f 0 _ (h.2 0).2.1)]
  refine ⟨cast eq.symm (evaluateFlag (chart H p e) h),?_⟩
  intro r d k
  refine (cast_heq _ _).trans ?_
  rw [chartFixed H e d (w r k)]
  exact fixedAction _ h f

section
variable {X Y Z X' Y' Z' : InfinityCategory.{u}}

lemma transportGood {f : Action X Y ⦋1⦌} {g : Action X' Y' ⦋1⦌}
    (e : X = X') (d : Y = Y') (ef : HEq f g)
    (h : ∀ x, Good x → Good (g x)) : ∀ x, Good x → Good (f x) := by
  cases e; cases d; cases ef; exact h
lemma moveNat {l : SimplexCategory} (α : l ⟶ m)
    {f : Action X Y m} {g : Action X Y l} {f' : Action X' Y' m} {g' : Action X' Y' l}
    (e : X = X') (d : Y = Y') (ef : HEq f f') (eg : HEq g g')
    (h : ∀ x, g' (X'.val.map α.op x) = Y'.val.map α.op (f' x)) :
    ∀ x, g (X.val.map α.op x) = Y.val.map α.op (f x) := by
  cases e; cases d; cases ef; cases eg; exact h

lemma moveUnit {f : Action X X m} {f' : Action X' X' m}
    (e : X = X') (ef : HEq f f') (h : ∀ x, f' x = x) : ∀ x, f x = x := by
  cases e; cases ef; exact h

lemma moveComp {f : Action X Y m} {g : Action Y Z m} {k : Action X Z m}
    {f' : Action X' Y' m} {g' : Action Y' Z' m} {k' : Action X' Z' m}
    (e : X = X') (d : Y = Y') (c : Z = Z') (ef : HEq f f') (eg : HEq g g') (ek : HEq k k')
    (h : ∀ x, k' x = g' (f' x)) : ∀ x, k x = g (f x) := by
  cases e; cases d; cases c; cases ef; cases eg; cases ek; exact h
end

include hi hl in
lemma boundaryPanel :
    ∃ G : Panel.{u} i, G.ob = objAt hi hl H ∧
      ∀ a b m s h k r (d : Missing i r), Fixes r s →
        HEq (G.act a b m s h k) (evaluateFlag (chart H r d) h) := by
  choose act matchChart using fun a b m (s : Flag n m) (h : Admissible a b s) (v : Visible i s) =>
    glueAction hi hl H h v
  refine ⟨⟨objAt hi hl H,act,?_,?_,?_,?_⟩,rfl,matchChart⟩
  · intro a b m s h k l f g u
    obtain ⟨r,d,w,_⟩ := adapted h k
    refine moveNat f (objChart hi hl H d a (w 0 _ (h.2 0).1))
      (objChart hi hl H d b (w 0 _ (h.2 0).2.1))
      (matchChart _ _ _ _ h k r d w) (matchChart _ _ _ _ g u r d (fun _ => w _)) ?_
    intro x
    unfold evaluateFlag
    rw [(chart H r d).natural _ _ _ _ h _ f g]
    exact NatTrans.naturality_apply ((chart H r d).act _ _ _ _ h) f.op
      (show (stdSimplex.obj m ⊗ ((chart H r d).ob a).val).obj (op m) from
        (stdSimplex.objEquiv.symm (𝟙 m),x))
  · intro a m s h k
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact moveUnit (objChart hi hl H d a (w 0 _ (h.2 0).1))
      (matchChart _ _ _ _ h k r d w) ((chart H r d).unit _ _ _ h (singletonFlag h))
  · intro a b c m s t z h g j u v w e
    obtain ⟨r,d,l,_⟩ := adapted j w
    have ls : Fixes r s := fun p x hx => l p x (by rw [e]; exact Or.inl hx)
    have lt : Fixes r t := fun p x hx => l p x (by rw [e]; exact Or.inr hx)
    exact moveComp (objChart hi hl H d a (ls 0 _ (h.2 0).1))
      (objChart hi hl H d b (lt 0 _ (g.2 0).1))
      (objChart hi hl H d c (lt 0 _ (g.2 0).2.1))
      (matchChart _ _ _ _ h u r d ls) (matchChart _ _ _ _ g v r d lt)
      (matchChart _ _ _ _ j w r d l) ((chart H r d).comp _ _ _ _ _ _ _ h g j e)
  · intro a b s h k
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact transportGood (objChart hi hl H d a (w 0 _ (h.2 0).1))
      (objChart hi hl H d b (w 0 _ (h.2 0).2.1))
      (matchChart _ _ _ _ h k r d w)
      (runGood _ ((chart H r d).inv _ _ _ _ h rfl))

/-- Every simplex of the parameter simplex is the restriction of its
universal simplex. Thus the evaluations determine the whole action. -/
lemma diagram_ext (X Y : Diagram.{u} n) (e : X.ob = Y.ob)
    (w : ∀ a b m (s : Flag n m) (h : Admissible a b s),
      HEq (evaluateFlag X h) (evaluateFlag Y h)) : X = Y := by
  obtain ⟨ob,act,inv,nat,unit,comp⟩ := X
  obtain ⟨ob',act',inv',nat',unit',comp'⟩ := Y
  change ob = ob' at e
  subst ob'
  suffices act = act' by subst act'; rfl
  funext a b m s h
  ext l z
  let f := stdSimplex.objEquiv z.1
  have k : Admissible a b (s ∘ f.toOrderHom) :=
    ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
  have u : run (act a b l.unop _ k) = run (act' a b l.unop _ k) :=
    eq_of_heq (w _ _ _ _ k)
  rw [nat _ _ _ _ h _ f k,nat' _ _ _ _ h _ f k] at u
  have v := congrFun u z.2
  change (act a b m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
    (act' a b m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at v
  rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = z.1 from
    stdSimplex.objEquiv.symm_apply_apply _] at v
  exact v

lemma evalCongr (X : Diagram.{u} n) (ob : Index n → InfinityCategory.{u})
    (q : ∀ a b m (s : Flag n m), Admissible a b s → Family m (ob a).val (ob b).val)
    (e : X.ob = ob) (w : HEq X.act q) (h : Admissible a b s) :
    HEq (evaluateFlag X h) (run (q a b m s h)) := by
  subst ob
  cases w
  rfl

include hi hl in
lemma extendDiagram : ∃ X : Diagram.{u} n, X.ob = objAt hi hl H ∧
    ∀ a b m (s : Flag n m) (h : Admissible a b s),
      Visible i s → ∀ r (d : Missing i r), Fixes r s →
      HEq (evaluateFlag X h) (evaluateFlag (chart H r d) h) := by
  obtain ⟨G,e,w⟩ := boundaryPanel hi hl H
  obtain ⟨q,hq,X,ex,wx⟩ := realizePanel hi hl (closePanel hi hl G)
  refine ⟨X,ex.trans e,?_⟩
  intro a b m s h v r d f
  have l : run (q a b m s h) = G.act a b m s h v := by
    funext x
    exact (hq a b m s h (supplied_visible h v) x).trans (via_visible G h v _ x)
  refine HEq.trans ?_ ((heq_of_eq l).trans (w a b m s h v r d f))
  exact evalCongr X _ q ex wx h

include hi hl in
lemma extendHorn : ∃ σ : stdSimplex.obj n ⟶ Categories.{u}, H = (horn n.len i).ι ≫ σ := by
  obtain ⟨X,e,w⟩ := extendDiagram hi hl H
  refine ⟨SSet.yonedaEquiv.symm (show Categories.obj (op n) from X),?_⟩
  ext l z
  let f : l.unop ⟶ n := stdSimplex.objEquiv z.val
  have vis : ∃ j, j ≠ i ∧ ∀ x, f.toOrderHom x ≠ j := by
    have hz := z.property
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at hz
    obtain ⟨j,hj⟩ := hz
    exact ⟨j,fun h => hj (Or.inr h),fun x h => hj (Or.inl ⟨x,h⟩)⟩
  obtain ⟨p,d,k⟩ := coverRange f vis
  have ze : (horn n.len i : SSet.{u+1}).map f.op (inHorn p d) = z := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext : 2
    exact funext k
  change H.app l z = X.restrict f
  refine (congrArg (H.app l) ze.symm).trans ((NatTrans.naturality_apply H f.op _).trans ?_)
  symm
  apply diagram_ext (X.restrict f) ((chart H p d).restrict f)
  · exact funext fun a => (congrFun e _).trans (objChart hi hl H d _ (k a))
  · intro a b m s h
    obtain ⟨j,hj,u⟩ := vis
    have v : Visible i (imageFlag f s) :=
      ⟨j,hj,by rintro _ ⟨x,_,hx⟩; exact u x hx⟩
    exact w _ _ _ _ (admissible_image f h) v p d (by rintro _ _ ⟨x,_,rfl⟩; exact k x)

theorem quasi : SSet.Quasicategory Mot.Categories.{u} where
  hornFilling' n i H hi hl := extendHorn (n := ⦋n+2⦌) (i := i) hi hl H

end GeoVolumeTwo.MotCategoriesQuasi
