import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IsoFactor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.QEquivalence
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RightIso
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SliceRestriction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A02

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.IsoFactor
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u
namespace FactorProof
set_option backward.defeqAttrib.useBackward true
variable {A B X Y Z : SSet.{u}}
open CategoryTheory.Limits MonoidalClosed

def full (P : A _⦋0⦌ → Prop) : A.Subcomplex where
  obj n := {x | ∀ k : n ⟶ Opposite.op ⦋0⦌, P (A.map k x)}
  map {n m} f x hx k := by simpa using hx (f ≫ k)

lemma incl {P : A _⦋0⦌ → Prop} (x : (full P : SSet) _⦋0⦌) : P x.val := by
  simpa using x.property (𝟙 _)

lemma restrict {P : A _⦋0⦌ → Prop} (f : B ⟶ A) (h : ∀ x, P (f.app _ x)) :
    Subcomplex.range f ≤ full P := by
  rintro n _ ⟨x,rfl⟩ k
  rw [← NatTrans.naturality_apply]
  exact h _

lemma covers {n : ℕ} {i : Fin (n+3)} (h₀ : 0 < i) (hn : i < Fin.last (n+2))
    (x : (Δ[n+2] : SSet.{u}) _⦋0⦌) : x ∈ Λ[n+2,i].obj _ := by
  rw [mem_horn_iff_notMem_range]
  by_cases h : x 0 = 0
  · refine ⟨_, ne_of_gt hn, ?_⟩
    rintro ⟨k,hk⟩
    rw [show k = 0 by omega,h] at hk
    omega
  · refine ⟨_, ne_of_lt h₀, ?_⟩
    rintro ⟨k,hk⟩
    exact h ((congrArg x (show 0 = k by omega)).trans hk)

lemma fullInner (P : A _⦋0⦌ → Prop) : InnerFibration (full P).ι := by
  constructor
  rintro _ _ _ ⟨i,h₀,hn⟩
  constructor
  intro a b sq
  have h := restrict (P := P) b (fun x => by
    let y : (Λ[_,i] : SSet) _⦋0⦌ := ⟨x,covers h₀ hn x⟩
    have e : (a.app _ y).val = b.app _ x := congr($(sq.w).app _ y)
    rw [← e]
    exact incl _)
  exact ⟨⟨Subcomplex.lift b h, (cancel_mono (full P).ι).mp (by
    rw [Category.assoc, Subcomplex.lift_ι, sq.w]), rfl⟩⟩

abbrev Paths (Y : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj Y
def ev (Y : SSet.{u}) : Paths Y ⊗ Δ[1] ⟶ Y :=
  (β_ _ _).hom ≫ uncurry (𝟙 (Paths Y))

lemma eval (f : A ⟶ Paths Y) :
    f ▷ Δ[1] ≫ ev Y = (β_ _ _).hom ≫ uncurry f := by
  unfold ev
  rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, Category.comp_id]

/-- First represent all paths with prescribed source, before restricting the vertices. -/
def Ambient (F : X ⟶ Y) {W : SSet.{u}} (r : W ⟶ X) (p : W ⊗ Δ[1] ⟶ Y) :=
  SSet.ι₀ ≫ p = r ≫ F ∧
  ∀ (B : SSet.{u}) (f : B ⟶ X) (h : B ⊗ Δ[1] ⟶ Y), SSet.ι₀ ≫ h = f ≫ F →
    ∃! b : B ⟶ W, b ≫ r = f ∧ b ▷ Δ[1] ≫ p = h

lemma ambient (F : X ⟶ Y) : ∃ (W : SSet.{u}) (r : W ⟶ X) (p : W ⊗ Δ[1] ⟶ Y),
    Ambient F r p := by
  let d := SSet.ι₀ ≫ ev Y
  let t := pullback.snd F d
  refine ⟨_, pullback.fst F d, t ▷ Δ[1] ≫ ev Y, ?_, ?_⟩
  · rw [ι₀_comp_assoc]
    exact (pullback.condition (f := F) (g := d)).symm
  intro B f h he
  let g : B ⟶ Paths Y := curry ((β_ B Δ[1]).inv ≫ h)
  have hg : g ▷ Δ[1] ≫ ev Y = h := by rw [eval]; simp [g]
  have e : f ≫ F = g ≫ d := by
    unfold d
    rw [← ι₀_comp_assoc, hg, he]
  refine ⟨pullback.lift f g e, ⟨pullback.lift_fst .., ?_⟩, ?_⟩
  · rw [← comp_whiskerRight_assoc, show pullback.lift f g e ≫ t = g from pullback.lift_snd .., hg]
  rintro b ⟨hb,hb'⟩
  apply pullback.hom_ext
  · rw [pullback.lift_fst,hb]
  · rw [pullback.lift_snd]
    rw [← comp_whiskerRight_assoc, eval, ← hg, eval] at hb'
    exact uncurry_injective ((cancel_epi _).mp hb')

lemma dichotomy {n : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj n) :
    (∀ k, (stdSimplex.objEquiv x.val).toOrderHom k = 0) ∨ (∀ k, (stdSimplex.objEquiv x.val).toOrderHom k = 1) := by
  have h : ¬ Function.Surjective (stdSimplex.asOrderHom x.val) := x.property
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  by_cases e : j = 0
  · right; intro k; have : (stdSimplex.objEquiv x.val).toOrderHom k ≠ j := hj k; exact (by decide : ∀ a b : Fin 2, a ≠ b → b = 0 → a = 1) _ _ this e
  · left; intro k; have : (stdSimplex.objEquiv x.val).toOrderHom k ≠ j := hj k; exact (by decide : ∀ a b : Fin 2, a ≠ b → b ≠ 0 → a = 0) _ _ this e

def ends (f g : A ⟶ Y) : A ⊗ (∂Δ[1] : SSet) ⟶ Y where
  app n := TypeCat.ofHom fun z => if (stdSimplex.objEquiv z.2.val).toOrderHom 0 = 0 then f.app n z.1 else g.app n z.1
  naturality n m k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    change (if (stdSimplex.objEquiv t.val).toOrderHom (k.unop.toOrderHom 0) = 0 then f.app _ (A.map k x) else g.app _ (A.map k x)) =
      Y.map k (if (stdSimplex.objEquiv t.val).toOrderHom 0 = 0 then f.app _ x else g.app _ x)
    rcases dichotomy t with h|h <;> simp [h,NatTrans.naturality_apply]

lemma ends_spec (f g : A ⟶ Y) (a b : A ⟶ A ⊗ (∂Δ[1] : SSet))
    (ha : a ≫ A ◁ ∂Δ[1].ι = SSet.ι₀) (hb : b ≫ A ◁ ∂Δ[1].ι = SSet.ι₁) :
    a ≫ ends f g = f ∧ b ≫ ends f g = g := by
  constructor
  · ext n x
    have e : ((a.app n x).1, (a.app n x).2.val) = (SSet.ι₀ (X := A)).app n x :=
      congr($(ha).app n x)
    have l : (a.app n x).1 = x := congrArg Prod.fst e
    have t : (stdSimplex.objEquiv (a.app n x).2.val).toOrderHom 0 = 0 := congrArg (fun z => (stdSimplex.objEquiv z.2).toOrderHom 0) e
    change (if _ then _ else _) = _
    split
    · exact congrArg (f.app n) l
    · contradiction
  · ext n x
    have e : ((b.app n x).1, (b.app n x).2.val) = (SSet.ι₁ (X := A)).app n x :=
      congr($(hb).app n x)
    have l : (b.app n x).1 = x := congrArg Prod.fst e
    have t : (stdSimplex.objEquiv (b.app n x).2.val).toOrderHom 0 = 1 := congrArg (fun z => (stdSimplex.objEquiv z.2).toOrderHom 0) e
    change (if _ then _ else _) = _
    split
    · rename_i h; exact (show (1 : Fin 2) ≠ 0 by decide) (t.symm.trans h) |>.elim
    · exact congrArg (g.app n) l

/-- Apply the pushout product theorem with the two time ends as the prescribed subdiagram. -/
lemma prism [Quasicategory Y] {n : ℕ} {i : Fin (n+1)} (h₀ : 0 < i) (hn : i < Fin.last n)
    (s : (Λ[n,i] : SSet) ⊗ Δ[1] ⟶ Y) (f g : Δ[n] ⟶ Y)
    (hs : SSet.ι₀ ≫ s = Λ[n,i].ι ≫ f) (ht : SSet.ι₁ ≫ s = Λ[n,i].ι ≫ g) :
    ∃ t : Δ[n] ⊗ Δ[1] ⟶ Y, Λ[n,i].ι ▷ Δ[1] ≫ t = s ∧ SSet.ι₀ ≫ t = f ∧ SSet.ι₁ ≫ t = g := by
  let j := (horn.{u} n i).ι
  let d := (boundary.{u} 1).ι
  let R := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) d j
  have e : d ▷ _ ≫ (β_ _ _).hom ≫ s = _ ◁ j ≫ (β_ _ _).hom ≫ ends f g := by
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc]
    congr 1
    have e' : j ▷ _ ≫ ends f g = ends (j ≫ f) (j ≫ g) := rfl
    rw [e']
    obtain ⟨a,b,ha,hb,extn⟩ := (prescribedEnds (Λ[n,i] : SSet)).1
    obtain ⟨e₀,e₁⟩ := ends_spec (j ≫ f) (j ≫ g) a b ha hb
    apply extn
    · rw [← Category.assoc,ha,hs,e₀]
    · rw [← Category.assoc,hb,ht,e₁]
  obtain ⟨w,hw,hw'⟩ := R.isPushout.exists_desc _ _ e
  let : HasLiftingProperty R.ι (terminal.from Y) :=
    prescribedPushout d _ inferInstance n i h₀ hn R
  have sq : CommSq w R.ι (terminal.from Y) (terminal.from _) := ⟨Subsingleton.elim ..⟩
  have l : Δ[1] ◁ j ≫ sq.lift = (β_ _ _).hom ≫ s := by
    rw [← show R.inl ≫ R.ι = Δ[1] ◁ j from R.inl_ι, Category.assoc,sq.fac_left,hw]
  have r : d ▷ Δ[n] ≫ sq.lift = (β_ _ _).hom ≫ ends f g := by
    rw [← show R.inr ≫ R.ι = d ▷ Δ[n] from R.inr_ι, Category.assoc,sq.fac_left,hw']
  refine ⟨(β_ _ _).hom ≫ sq.lift, ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc,l]; simp
  obtain ⟨a,b,ha,hb,_⟩ := (prescribedEnds (Δ[n] : SSet.{u})).1
  rw [← ha,← hb, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,r]
  simpa using ends_spec f g a b ha hb

variable {W : SSet.{u}} {F : X ⟶ Y} {r : W ⟶ X} {p : W ⊗ Δ[1] ⟶ Y}

lemma Ambient.ext (D : Ambient F r p) {a b : A ⟶ W}
    (e : a ≫ r = b ≫ r) (h : a ▷ Δ[1] ≫ p = b ▷ Δ[1] ≫ p) : a = b :=
  (D.2 _ (b ≫ r) (b ▷ Δ[1] ≫ p) (by rw [ι₀_comp_assoc,D.1,Category.assoc])).unique
    ⟨e,h⟩ ⟨rfl,rfl⟩

lemma Ambient.inner [Quasicategory X] [Quasicategory Y] (D : Ambient F r p) :
    InnerFibration (SSet.ι₁ ≫ p) := by
  constructor
  rintro _ _ _ ⟨i,h₀,hn⟩
  constructor
  intro a b sq
  obtain ⟨f,hf⟩ := Quasicategory.hornFilling' (a ≫ r) h₀ hn
  obtain ⟨t,ht,h₁,h₂⟩ := prism h₀ hn (a ▷ Δ[1] ≫ p) (f ≫ F) b
    (by rw [ι₀_comp_assoc,D.1,← Category.assoc,hf,Category.assoc])
    (by rw [ι₁_comp_assoc,sq.w])
  obtain ⟨c,⟨hc,hc'⟩,_⟩ := D.2 _ f t h₁
  refine ⟨⟨c,D.ext ?_ ?_, ?_⟩⟩
  · rw [Category.assoc,hc,hf]
  · rw [comp_whiskerRight_assoc,hc',ht]
  · rw [← ι₁_comp_assoc,hc',h₂]

def path (p : A ⊗ Δ[1] ⟶ Y) (x : A _⦋0⦌) := lift (SSet.const x) (𝟙 Δ[1]) ≫ p

lemma path_pre (f : B ⟶ A) (p : A ⊗ Δ[1] ⟶ Y) (x : B _⦋0⦌) :
    path (f ▷ Δ[1] ≫ p) x = path p (f.app _ x) := by
  unfold path
  rw [← Category.assoc]
  congr 1
  ext <;> simp

variable [Quasicategory Y]
def ok (u : Δ[1] ⟶ Y) : Prop :=
  ∃ (x y : Y _⦋0⦌) (e : Edge x y), yonedaEquiv.symm e.edge = u ∧ IsIso (edgeClass e)
def P (p : W ⊗ Δ[1] ⟶ Y) (x : W _⦋0⦌) := ok (path p x)

lemma rep (D : Ambient F r p) :
    represents F ((full (P p)).ι ≫ r) ((full (P p)).ι ▷ Δ[1] ≫ p) := by
  refine ⟨by rw [ι₀_comp_assoc,D.1,Category.assoc], ?_, ?_⟩
  · intro x
    change ok (path _ x)
    rw [path_pre]
    exact incl x
  intro B f h he hg
  obtain ⟨c,⟨hc,hc'⟩,uniq⟩ := D.2 B f h he
  have hr := restrict (P := P p) c (fun x => by
    unfold P; rw [← path_pre,hc']; exact hg x)
  refine ⟨Subcomplex.lift c hr, ⟨hc,hc'⟩, ?_⟩
  rintro b ⟨e,e'⟩
  apply (cancel_mono (full (P p)).ι).mp
  exact uniq _ ⟨by rw [Category.assoc,e],by rw [comp_whiskerRight_assoc,e']⟩

section
variable {V : A _⦋0⦌ → Prop} {x y z : (full V : SSet) _⦋0⦌}
lemma liftEdge (e : Edge x.val y.val) :
    ∃ g : Edge x y, g.map (full V).ι = e := by
  have h : e.edge ∈ (full V).obj _ := by
    intro k
    have d : k = (SimplexCategory.δ (1 : Fin 2)).op ∨ k = (SimplexCategory.δ (0 : Fin 2)).op := by
      have a : k.unop.toOrderHom 0 = 0 ∨ k.unop.toOrderHom 0 = 1 :=
        (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) _
      rcases a with a|a
      · left; apply Quiver.Hom.unop_inj; ext i : 3; fin_cases i; exact a
      · right; apply Quiver.Hom.unop_inj; ext i : 3; fin_cases i; exact a
    rcases d with rfl|rfl
    · change V (A.δ 1 e.edge); rw [e.src_eq]; exact incl x
    · change V (A.δ 0 e.edge); rw [e.tgt_eq]; exact incl y
  exact ⟨Edge.mk ⟨e.edge,h⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),Edge.ext rfl⟩

lemma liftTri (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (s : Edge.CompStruct (a.map (full V).ι) (b.map (full V).ι) (c.map (full V).ι)) :
    Nonempty (Edge.CompStruct a b c) := by
  have h : s.simplex ∈ (full V).obj _ := by
    intro k
    have d : ∃ (i : Fin 3) (j : Fin 2), k = (SimplexCategory.δ j ≫ SimplexCategory.δ i).op := by
      have t : ∃ (i : Fin 3) (j : Fin 2), k.unop.toOrderHom 0 =
          (SimplexCategory.δ j ≫ SimplexCategory.δ i).toOrderHom 0 :=
        (by decide : ∀ v : Fin 3, ∃ (i : Fin 3) (j : Fin 2), v =
          (SimplexCategory.δ j ≫ SimplexCategory.δ i).toOrderHom 0) _
      obtain ⟨i,j,t⟩ := t
      refine ⟨i,j,?_⟩
      apply Quiver.Hom.unop_inj; ext l : 3; fin_cases l; exact t
    obtain ⟨i,j,rfl⟩ := d
    rw [op_comp,Functor.map_comp,types_comp_apply]
    change V (A.δ j (A.δ i s.simplex))
    fin_cases i
    · erw [s.d₀]; exact b.edge.property (SimplexCategory.δ j).op
    · erw [s.d₁]; exact c.edge.property (SimplexCategory.δ j).op
    · erw [s.d₂]; exact a.edge.property (SimplexCategory.δ j).op
  exact ⟨⟨⟨s.simplex,h⟩,Subtype.ext s.d₂,Subtype.ext s.d₀,Subtype.ext s.d₁⟩⟩

/-- An inverse and its two triangles use only the original vertices. -/
lemma reflect [Quasicategory A] [Quasicategory (full V : SSet)] (a : Edge x y)
    (ha : IsIso (edgeClass (a.map (full V).ι))) : IsIso (edgeClass a) := by
  obtain ⟨b,hb⟩ := EdgeProof.surj (inv (edgeClass (a.map (full V).ι)))
  obtain ⟨g,hg⟩ := liftEdge (x := y) (y := x) b
  refine ⟨edgeClass g, ?_, ?_⟩
  · rw [← edgeTheory.unit]
    apply (EdgeProof.triangle ..).mp
    apply liftTri
    apply ((EdgeProof.triangle ..).mpr ?_).some
    rw [hg,hb,Edge.map_id,edgeTheory.unit,IsIso.hom_inv_id]
  · rw [← edgeTheory.unit]
    apply (EdgeProof.triangle ..).mp
    apply liftTri
    apply ((EdgeProof.triangle ..).mpr ?_).some
    rw [hg,hb,Edge.map_id,edgeTheory.unit,IsIso.inv_hom_id]
end

open Blocks Gluing Gluing.Piece Opposite
def cut (n : SimplexCategory) (t : n ⟶ ⦋1⦌) : n ⟶ cat ⦋0⦌ n :=
  SimplexCategory.Hom.mk ⟨fun k => if t.toOrderHom k = 0 then
    (left ⦋0⦌ n).toOrderHom 0 else (right ⦋0⦌ n).toOrderHom k, by
      intro i j h
      have e := t.toOrderHom.monotone h
      dsimp only
      split <;> split
      · exact le_rfl
      · exact Fin.zero_le _
      · exact False.elim (by rename_i hi hj; exact hi (le_antisymm (e.trans hj.le) (Fin.zero_le _)))
      · exact (right ⦋0⦌ n).toOrderHom.monotone h⟩

lemma cut_map {n m : SimplexCategory} (f : m ⟶ n) (t : n ⟶ ⦋1⦌) :
    f ≫ cut n t = cut m (f ≫ t) ≫ block (𝟙 _) f := by
  ext i : 3
  change (if t.toOrderHom (f.toOrderHom i) = 0 then _ else _) =
    (block (𝟙 ⦋0⦌) f).toOrderHom (if t.toOrderHom (f.toOrderHom i) = 0 then _ else _)
  split
  · exact congrArg (fun g => g.toOrderHom 0) (left_block (𝟙 ⦋0⦌) f).symm
  · exact congrArg (fun g => g.toOrderHom i) (right_block (𝟙 ⦋0⦌) f).symm

/-- Collapse time zero to the cone point of the left slice test diagram. -/
def collapse (A : SSet.{u}) : A ⊗ Δ[1] ⟶ Join Δ[0] A where
  app n := TypeCat.ofHom fun z => Quot.mk _ (pair (unitCell ⦋0⦌) z.1
    (cut n.unop (stdSimplex.objEquiv z.2)))
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    change Quot.mk _ (pair _ (A.map f x) (cut m.unop (f.unop ≫ stdSimplex.objEquiv t))) =
      Quot.mk _ (pair _ x (f.unop ≫ cut n.unop (stdSimplex.objEquiv t)))
    rw [cut_map]
    symm
    have e := Quot.sound (Glue.reindex (i := m) (unitCell.{u} ⦋0⦌) x (𝟙 _) f.unop
      (cut m.unop (f.unop ≫ stdSimplex.objEquiv t)))
    exact e

lemma collapse_zero : SSet.ι₀ ≫ collapse A =
    SSet.const (unitCell ⦋0⦌) ≫ JoinLeft Δ[0] A := by
  ext n x
  have e := Quot.sound (Glue.frontFace (i := n) (unitCell.{u} ⦋0⦌) x (toPoint n.unop))
  exact e

lemma collapse_one : SSet.ι₁ ≫ collapse A = JoinRight Δ[0] A := by
  ext n x
  have e := Quot.sound (Glue.backFace (i := n) (unitCell.{u} ⦋0⦌) x (𝟙 n.unop))
  rw [op_id,A.map_id] at e
  exact e

lemma collapse_pre (f : A ⟶ B) :
    f ▷ Δ[1] ≫ collapse B = collapse A ≫ JoinMap (𝟙 _) f := rfl

def val (a b : Fin 2) : Fin 3 := if b = 0 then 0 else a.succ
def sqMap : Δ[1] ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) where
  app _ := TypeCat.ofHom fun x => stdSimplex.objMk
    ⟨fun k => val ((stdSimplex.objEquiv x.1).toOrderHom k) ((stdSimplex.objEquiv x.2).toOrderHom k),
      fun _ _ h => (by decide : ∀ a b c d : Fin 2, a ≤ c → b ≤ d → val a b ≤ val c d) _ _ _ _
        ((stdSimplex.objEquiv x.1).toOrderHom.monotone h) ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩
  naturality _ _ _ := rfl

lemma sq_eq : collapse Δ[1] ≫ (JoinSimplexIso.{u} ⦋0⦌ ⦋1⦌).hom = sqMap := by
  ext n x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  let f := stdSimplex.objEquiv x.1
  let t := stdSimplex.objEquiv x.2
  change (block (𝟙 ⦋0⦌) f).toOrderHom (cut n.unop t |>.toOrderHom k) =
    val (f.toOrderHom k) (t.toOrderHom k)
  unfold val
  change (block (𝟙 ⦋0⦌) f).toOrderHom (if t.toOrderHom k = 0 then _ else _) = _
  split
  · rfl
  · refine Eq.trans ( congrArg (fun g => g.toOrderHom k) (right_block (𝟙 ⦋0⦌) f)) ?_
    exact (by decide : ∀ a : Fin 2, (right ⦋0⦌ ⦋1⦌).toOrderHom a = a.succ) (f.toOrderHom k)

lemma sq_zero : stdSimplex.δ (1 : Fin 2) ▷ Δ[1] ≫ sqMap.{u} =
    snd _ _ ≫ stdSimplex.δ (2 : Fin 3) := by
  ext n x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (by decide : ∀ a : Fin 1, ∀ b : Fin 2,
    val ((SimplexCategory.δ (1 : Fin 2)).toOrderHom a) b =
    (SimplexCategory.δ (2 : Fin 3)).toOrderHom b)
      ((stdSimplex.objEquiv x.1).toOrderHom k) ((stdSimplex.objEquiv x.2).toOrderHom k)

lemma sq_one : stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ sqMap.{u} =
    snd _ _ ≫ stdSimplex.δ (1 : Fin 3) := by
  ext n x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (by decide : ∀ a : Fin 1, ∀ b : Fin 2,
    val ((SimplexCategory.δ (0 : Fin 2)).toOrderHom a) b =
    (SimplexCategory.δ (1 : Fin 3)).toOrderHom b)
      ((stdSimplex.objEquiv x.1).toOrderHom k) ((stdSimplex.objEquiv x.2).toOrderHom k)

lemma sq_min : sqMap.{u} ≫ stdSimplex.σ (0 : Fin 2) = meet := by
  ext n x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (by decide : ∀ a b : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom (val a b) = a ⊓ b)
    ((stdSimplex.objEquiv x.1).toOrderHom k) ((stdSimplex.objEquiv x.2).toOrderHom k)

lemma ok_edge {x y : Y _⦋0⦌} (e : Edge x y) (h : ok (yonedaEquiv.symm e.edge)) :
    IsIso (edgeClass e) := by
  obtain ⟨a,b,f,hf,i⟩ := h
  have E := SSet.yonedaEquiv.symm.injective hf
  have ex : a = x := by rw [← f.src_eq,E,e.src_eq]
  have ey : b = y := by rw [← f.tgt_eq,E,e.tgt_eq]
  subst a b
  rwa [← show f = e from Edge.ext E]

lemma ok_iff (u : Δ[1] ⟶ Y) {x y : Y _⦋0⦌}
    (h : stdSimplex.δ 1 ≫ u = SSet.const x) (k : stdSimplex.δ 0 ≫ u = SSet.const y)
    (i : ok u) : ∃ e : Edge x y, yonedaEquiv.symm e.edge = u ∧ IsIso (edgeClass e) := by
  obtain ⟨a,b,e,rfl,he⟩ := i
  rw [stdSimplex.δ_comp_yonedaEquiv_symm,e.src_eq,← yonedaEquiv_symm_zero] at h
  rw [stdSimplex.δ_comp_yonedaEquiv_symm,e.tgt_eq,← yonedaEquiv_symm_zero] at k
  obtain rfl := SSet.yonedaEquiv.symm.injective h
  obtain rfl := SSet.yonedaEquiv.symm.injective k
  exact ⟨e,rfl,he⟩

lemma ok_const (x : Y _⦋0⦌) : ok (SSet.const x) :=
  ⟨_,_,Edge.id x,by simp; rw [← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const],by rw [edgeTheory.unit]; infer_instance⟩

lemma ok_map [Quasicategory A] (u : Δ[1] ⟶ A) (h : ok u) (f : A ⟶ Y) : ok (u ≫ f) := by
  obtain ⟨a,b,e,rfl,he⟩ := h
  refine ⟨_,_,e.map f,(yonedaEquiv_symm_comp e.edge f).symm,?_⟩
  rw [← edgeTheory.push_class]
  exact (edgeTheory.map f).map_isIso (edgeClass e)

lemma ok_left [Quasicategory A] (u : Δ[1] ⟶ A) (f : A ⟶ Y) (hf : IsLeftFibration f)
    (h : ok (u ≫ f)) : ok u := by
  let e := Edge.mk (yonedaEquiv u) rfl rfl
  refine ⟨_,_,e,Equiv.symm_apply_apply ..,IsoProof.leftReflect f hf e (ok_edge _ ?_)⟩
  change ok (yonedaEquiv.symm (f.app _ (yonedaEquiv u)))
  rwa [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply]

omit [Quasicategory Y] in
lemma path_zero (h : A ⊗ Δ[1] ⟶ Y) (x : A _⦋0⦌) :
    stdSimplex.δ 1 ≫ path h x = SSet.const ((SSet.ι₀ ≫ h).app _ x) := by
  rw [stdSimplex.δ_one_eq_const,← const_comp]; unfold path; rw [← Category.assoc,← Category.assoc]; congr 1
omit [Quasicategory Y] in
lemma path_one (h : A ⊗ Δ[1] ⟶ Y) (x : A _⦋0⦌) :
    stdSimplex.δ 0 ≫ path h x = SSet.const ((SSet.ι₁ ≫ h).app _ x) := by
  rw [stdSimplex.δ_zero_eq_const,← const_comp]; unfold path; rw [← Category.assoc,← Category.assoc]; congr 1

open SliceJoinProof
/-- A triangle with invertible last edge gives an invertible square in the unrestricted pullback. -/
lemma square [Quasicategory W] (D : Ambient F r p)
    (x : X _⦋0⦌) {y z : Y _⦋0⦌} (a : Edge (F.app _ x) y) (b : Edge y z)
    (c : Edge (F.app _ x) z) (s : Edge.CompStruct a b c) (hb : IsIso (edgeClass b)) :
    ∃ u : Δ[1] ⟶ W, ok u ∧ u ≫ r = SSet.const x ∧
      u ▷ Δ[1] ≫ p = sqMap ≫ yonedaEquiv.symm s.simplex ∧
      u ≫ SSet.ι₁ ≫ p = yonedaEquiv.symm b.edge := by
  let d : Δ[0] ⟶ Y := SSet.const (F.app _ x)
  let T := Specs.JointFoundations.FND08.DualSlice d
  let π := Specs.JointFoundations.FND08.DualSliceProjection d
  have hl : IsLeftFibration π := dualSliceProjectionLeft inferInstance d
  have : InnerFibration π := by
    constructor
    rintro _ _ _ ⟨i,h₀,hn⟩
    exact hl _ i hn
  have : Quasicategory T := quasicategory_of_innerFibration π
  let w := (JoinSimplexIso ⦋0⦌ ⦋1⦌).hom ≫ yonedaEquiv.symm s.simplex
  have h : Specs.JointFoundations.FND08.JoinLeft _ _ ≫ w = d := by
    have e : Specs.JointFoundations.FND08.JoinLeft _ _ ≫ (JoinSimplexIso.{u} ⦋0⦌ ⦋1⦌).hom =
        stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) := by
      ext n v; apply stdSimplex.objEquiv.injective; ext k : 3
      exact (by decide : ∀ j : Fin 1, (left ⦋0⦌ ⦋1⦌).toOrderHom j =
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)).toOrderHom j)
        ((stdSimplex.objEquiv v).toOrderHom k)
    unfold w
    rw [← Category.assoc,e,Category.assoc,stdSimplex.δ_comp_yonedaEquiv_symm,s.d₂,
      stdSimplex.δ_comp_yonedaEquiv_symm,a.src_eq,yonedaEquiv_symm_zero]
  let v := L.cur d w h
  have hv : v ≫ π = yonedaEquiv.symm b.edge := by
    change v ≫ Specs.JointFoundations.FND08.DualSliceProjection d = _
    rw [← L.proj, L.unc_cur]
    have e : Specs.JointFoundations.FND08.JoinRight _ _ ≫ (JoinSimplexIso.{u} ⦋0⦌ ⦋1⦌).hom =
        stdSimplex.δ (0 : Fin 3) := by
      ext n t; apply stdSimplex.objEquiv.injective; ext k : 3
      exact (by decide : ∀ j : Fin 2, (right ⦋0⦌ ⦋1⦌).toOrderHom j =
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom j) ((stdSimplex.objEquiv t).toOrderHom k)
    unfold w
    rw [← Category.assoc,e,stdSimplex.δ_comp_yonedaEquiv_symm,s.d₀]
  have iv : ok v := ok_left v π hl (by rw [hv]; exact ⟨_,_,b,rfl,hb⟩)
  let m := L.unc (𝟙 T : Specs.JointFoundations.FND08.DualSlice d ⟶ _)
  obtain ⟨g,⟨gr,gp⟩,_⟩ := D.2 T (SSet.const x) (collapse T ≫ m) (by
    rw [← Category.assoc,collapse_zero,Category.assoc]
    unfold m
    rw [L.fixed,const_comp]
    simp [d])
  refine ⟨v ≫ g,ok_map v iv g,by rw [Category.assoc,gr,comp_const],?_,?_⟩
  · rw [comp_whiskerRight_assoc,gp,← Category.assoc,collapse_pre,Category.assoc]
    unfold m
    rw [← L.pre,Category.comp_id,L.unc_cur,← Category.assoc _ (JoinSimplexIso _ _).hom,sq_eq]
  · rw [Category.assoc,← ι₁_comp_assoc,gp,← Category.assoc SSet.ι₁,collapse_one]
    unfold m
    rw [L.proj,Category.id_comp]
    exact hv

omit [Quasicategory Y] in
lemma const_path (x : W _⦋0⦌) (p : W ⊗ Δ[1] ⟶ Y) :
    (SSet.const (X := Δ[0]) x) ▷ Δ[1] ≫ p = snd _ _ ≫ path p x := rfl

omit [Quasicategory Y] in
lemma inject_path (a b : Δ[1] ⟶ Y)
    (h : snd (Δ[0] : SSet.{u}) Δ[1] ≫ a = snd _ _ ≫ b) : a = b := by
  let t : Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] := lift (SSet.const (unitCell ⦋0⦌)) (𝟙 _)
  simpa [t] using congrArg (fun f => t ≫ f) h

omit [Quasicategory Y] in
lemma srcPath (e : W _⦋1⦌) (p : W ⊗ Δ[1] ⟶ Y) :
    stdSimplex.δ 1 ▷ Δ[1] ≫ (yonedaEquiv.symm e) ▷ Δ[1] ≫ p =
    snd _ _ ≫ path p (W.δ 1 e) := by
  rw [← comp_whiskerRight_assoc,stdSimplex.δ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,const_path]

omit [Quasicategory Y] in
lemma tgtPath (e : W _⦋1⦌) (p : W ⊗ Δ[1] ⟶ Y) :
    stdSimplex.δ 0 ▷ Δ[1] ≫ (yonedaEquiv.symm e) ▷ Δ[1] ≫ p =
    snd _ _ ≫ path p (W.δ 0 e) := by
  rw [← comp_whiskerRight_assoc,stdSimplex.δ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,const_path]

omit [Quasicategory Y] in
lemma Ambient.vertex (D : Ambient F r p) {x y : W _⦋0⦌}
    (hr : r.app _ x = r.app _ y) (hp : path p x = path p y) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_zero,yonedaEquiv_symm_zero]
  exact D.ext (by rw [const_comp,const_comp,hr]) (by rw [const_path,const_path,hp])

lemma getPath (D : Ambient F r p) (x : W _⦋0⦌) (hx : P p x) :
    ∃ e : Edge (F.app _ (r.app _ x)) ((SSet.ι₁ ≫ p).app _ x),
      yonedaEquiv.symm e.edge = path p x ∧ IsIso (edgeClass e) :=
  ok_iff _ (by rw [path_zero,D.1]; rfl) (path_one p x) hx

lemma liftIso [Quasicategory W] [Quasicategory (full (P p) : SSet)] (D : Ambient F r p)
    (i : InnerFibration (SSet.ι₁ ≫ p)) :
    IsIsofibration ((full (P p)).ι ≫ SSet.ι₁ ≫ p) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (fullInner _).mem i.mem⟩, ?_⟩
  intro x z b hb
  obtain ⟨a,ha,ia⟩ := getPath D x.val (incl x)
  change IsIso (edgeClass b) at hb
  obtain ⟨c,hc⟩ := EdgeProof.surj (edgeClass a ≫ edgeClass b)
  obtain ⟨s⟩ := (EdgeProof.triangle a b c).mpr hc.symm
  obtain ⟨u,iu,ur,up,uq⟩ := square D _ a b c s hb
  let e := yonedaEquiv u
  have eu : yonedaEquiv.symm e = u := Equiv.symm_apply_apply ..
  have hs : W.δ 1 e = x.val := by
    apply D.vertex
    · apply SSet.yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp,← stdSimplex.δ_comp_yonedaEquiv_symm,Category.assoc,eu,ur,
        comp_const,yonedaEquiv_symm_zero]
    · apply inject_path
      rw [← srcPath,eu,up,← Category.assoc,sq_zero,Category.assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm,s.d₂,ha]
  have ht : P p (W.δ 0 e) := by
    have eq : path p (W.δ 0 e) = yonedaEquiv.symm c.edge := by
      apply inject_path
      rw [← tgtPath,eu,up,← Category.assoc,sq_one,Category.assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm,s.d₁]
    exact ⟨_,_,c,eq.symm,by rw [hc]; exact IsIso.comp_isIso' ia hb⟩
  let y : (full (P p) : SSet) _⦋0⦌ := ⟨_,by
    intro k
    have ek : k = 𝟙 _ := by apply Quiver.Hom.unop_inj; ext t : 3; exact (by decide : ∀ a b : Fin 1, a = b) _ _
    rw [ek,W.map_id]; exact ht⟩
  let f : Edge x.val y.val := Edge.mk e hs rfl
  obtain ⟨g,hg⟩ := liftEdge (x := x) (y := y) f
  refine ⟨y,g,reflect g ?_,?_⟩
  · rw [hg]; exact ok_edge f (by change ok (yonedaEquiv.symm e); rwa [eu])
  · change (SSet.ι₁ ≫ p).app _ (g.map (full (P p)).ι).edge = b.edge
    rw [hg]
    apply SSet.yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp]
    exact (congrArg (fun v => v ≫ SSet.ι₁ ≫ p) eu).trans uq

def K (A : SSet.{u}) := (α_ A Δ[1] Δ[1]).hom ≫ A ◁ meet

lemma K0 (A : SSet.{u}) : SSet.ι₀ ≫ K A = fst _ _ ≫ SSet.ι₀ := by
  ext n x
  · rfl
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (by decide : ∀ a : Fin 2, a ⊓ 0 = 0) ((stdSimplex.objEquiv x.2).toOrderHom k)

lemma Kstart (A : SSet.{u}) : (SSet.ι₀ (X := A)) ▷ Δ[1] ≫ K A = fst _ _ ≫ SSet.ι₀ := by
  ext n x
  · rfl
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (by decide : ∀ a : Fin 2, 0 ⊓ a = 0) ((stdSimplex.objEquiv x.2).toOrderHom k)

lemma Kend (A : SSet.{u}) : (SSet.ι₁ (X := A)) ▷ Δ[1] ≫ K A = 𝟙 _ := by
  ext n x
  · rfl
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact (by decide : ∀ a : Fin 2, 1 ⊓ a = a) ((stdSimplex.objEquiv x.2).toOrderHom k)

lemma goodConst (f : A ⟶ Y) : good (fst _ Δ[1] ≫ f) := by
  intro x
  change ok (path _ x)
  unfold path
  rw [lift_fst_assoc,const_comp]
  exact ok_const _

lemma goodK {h : A ⊗ Δ[1] ⟶ Y} (e : good h) : good (K A ≫ h) := by
  rintro ⟨x,t⟩
  have ht : t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j <;> simp
  rcases ht with rfl|rfl
  · change ok (path (K A ≫ h) (SSet.ι₀.app _ x))
    rw [← path_pre,← Category.assoc,Kstart,Category.assoc]
    exact goodConst _ x
  · change ok (path (K A ≫ h) (SSet.ι₁.app _ x))
    rw [← path_pre,← Category.assoc,Kend,Category.id_comp]
    exact e x

/-- The degenerate triangle for the left unit collapses to the minimum square. -/
lemma component [Quasicategory W] [Quasicategory (full (P p) : SSet)] (D : Ambient F r p)
    (H : (full (P p) : SSet) ⊗ Δ[1] ⟶ (full (P p) : SSet))
    (hr : H ≫ (full (P p)).ι ≫ r = fst _ _ ≫ (full (P p)).ι ≫ r)
    (hp : H ▷ Δ[1] ≫ (full (P p)).ι ▷ Δ[1] ≫ p =
      K _ ≫ (full (P p)).ι ▷ Δ[1] ≫ p)
    (x : (full (P p) : SSet) _⦋0⦌) : ok (path H x) := by
  let i := (full (P p)).ι
  obtain ⟨a,ha,ia⟩ := getPath D x.val (incl x)
  obtain ⟨u,iu,ur,up,_⟩ := square D _ (.id _) a a (.idComp a) ia
  have eu : path H x ≫ i = u := by
    apply D.ext
    · unfold path i
      rw [Category.assoc,Category.assoc,hr,lift_fst_assoc,const_comp,ur]
      rfl
    · unfold path i
      rw [comp_whiskerRight_assoc,comp_whiskerRight_assoc,hp,up]
      change _ = sqMap ≫ yonedaEquiv.symm (Y.σ 0 a.edge)
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm,← Category.assoc sqMap,sq_min,ha]
      rfl
  let e := Edge.mk (yonedaEquiv (path H x)) rfl rfl
  refine ⟨_,_,e,Equiv.symm_apply_apply ..,reflect e (ok_edge _ ?_)⟩
  change ok (yonedaEquiv.symm (i.app _ (yonedaEquiv (path H x))))
  rwa [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply,eu]

lemma natural [Quasicategory X] (f g : A ⟶ X) [Quasicategory A] (h : A ⊗ Δ[1] ⟶ X)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) (hg : good h) :
    IsNaturalEquivalence f g h := by
  refine ⟨h₀,h₁,fun x => ?_⟩
  exact ok_iff (path h x) (by rw [path_zero,h₀]) (by rw [path_one,h₁]) (hg x)

lemma finish [Quasicategory X] [Quasicategory Z] {R : Z ⟶ X} {h : Z ⊗ Δ[1] ⟶ Y}
    (E : represents F R h)
    (cert : ∀ H : Z ⊗ Δ[1] ⟶ Z, H ≫ R = fst _ _ ≫ R →
      H ▷ Δ[1] ≫ h = K _ ≫ h → good H) :
    ∃ (j : X ⟶ Z) (H : Z ⊗ Δ[1] ⟶ Z),
      j ▷ Δ[1] ≫ h = fst _ _ ≫ F ∧ j ≫ SSet.ι₁ ≫ h = F ∧ j ≫ R = 𝟙 X ∧
      H ≫ R = fst _ _ ≫ R ∧ H ▷ Δ[1] ≫ h = K _ ≫ h ∧
      IsNaturalEquivalence (R ≫ j) (𝟙 Z) H ∧ CategoricalEquivalence j := by
  obtain ⟨j,⟨jr,jp⟩,_⟩ := E.2.2 X (𝟙 X) (fst _ _ ≫ F) (by simp) (goodConst _)
  obtain ⟨H,⟨hr,hp⟩,_⟩ := E.2.2 _ (fst _ _ ≫ R) (K _ ≫ h)
    (by rw [← Category.assoc,K0,Category.assoc,E.1,Category.assoc]) (goodK E.2.1)
  have hs : SSet.ι₀ ≫ H = R ≫ j := by
    apply (E.2.2 Z R (fst _ _ ≫ R ≫ F) (by simp) (goodConst _)).unique
    · constructor
      · rw [Category.assoc,hr,ι₀_fst_assoc]
      · rw [comp_whiskerRight_assoc,hp,← Category.assoc,Kstart,Category.assoc,E.1]
    · constructor
      · rw [Category.assoc,jr,Category.comp_id]
      · rw [comp_whiskerRight_assoc,jp]; rfl
  have he : SSet.ι₁ ≫ H = 𝟙 Z := by
    apply (E.2.2 Z R h E.1 E.2.1).unique
    · constructor
      · rw [Category.assoc,hr,ι₁_fst_assoc]
      · rw [comp_whiskerRight_assoc,hp,← Category.assoc,Kend,Category.id_comp]
    · simp
  have nh := natural _ _ H hs he (cert H hr hp)
  refine ⟨j,H,jp,?_,jr,hr,hp,nh,R,?_,H,nh⟩
  · rw [← ι₁_comp_assoc,jp,ι₁_fst_assoc]
  · rw [jr]
    exact ⟨_,natural _ _ (fst _ _ ≫ 𝟙 X) (by simp) (by simp) (goodConst _)⟩
end FactorProof

open FactorProof
theorem isoFactor : Specs.JointFoundations.FND08.IsoFactor.result.{u} := by
  intro X Y hx hy F
  obtain ⟨W,r,p,D⟩ := ambient F
  have hi := D.inner
  have hw : Quasicategory W := quasicategory_of_innerFibration (SSet.ι₁ ≫ p)
  have hf := fullInner (P p)
  have hz := quasicategory_of_innerFibration (full (P p)).ι
  have i := liftIso D hi
  have ii : IsIsofibration (SSet.ι₁ ≫ (full (P p)).ι ▷ Δ[1] ≫ p) := by
    rw [ι₁_comp_assoc]; exact i
  obtain ⟨j,H,jp,jq,jr,hr,hp,nh,c⟩ := finish (rep D) (fun H hr hp x => component D H hr hp x)
  exact ⟨_,hz,_,_,j,_,H,rep D,rfl,jp,jq,ii,jr,hr,hp,nh,c⟩
end JointFoundations.FND08
