import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.PinchedModel
open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.Wide
open Specs.JointFoundations.FND08
open Specs.JointFoundations.FND08.Wide HC Blocks
universe u v
variable {n m d e k l : SimplexCategory}
abbrev W := Specs.JointFoundations.FND08.Wide.W.{u}
abbrev pinch := Specs.JointFoundations.FND08.Wide.pinch.{u}

theorem Canonical : Specs.JointFoundations.FND08.Wide.Canonical.{u} := by
  intro n d a b
  have H : ∀ x y : Flag n d, Rel x y ↔ normal x = normal y := by
    intro x y
    unfold Specs.JointFoundations.FND08.Wide.Rel
    rw [PQ.Canonical,PQ.Canonical]
    exact ⟨fun h => Specs.JointFoundations.FND08.Wide.Flag.ext h.1 h.2,fun h => ⟨congrArg Specs.JointFoundations.FND08.Wide.Flag.low h,congrArg Specs.JointFoundations.FND08.Wide.Flag.high h⟩⟩
  exact ⟨fun h => congrArg (fun z : Cell.{u} n d =>
      Quot.lift normal (fun x y => (H x y).mp) z.down) h,
    fun h => congrArg ULift.up (Quot.sound ((H a b).mpr h))⟩

lemma reduce (a : Flag n d) : mk.{u} a = mk (normal a) :=
  congrArg ULift.up (Quot.sound (show Rel a (normal a) from ⟨PQ.reduce _,PQ.reduce _⟩))

lemma face_iff (I : Set (V n)) (a : Flag n d) :
    Face I (mk.{u} a) ↔ Supported (normal a) I := by
  constructor
  · rintro ⟨b,h,hb⟩
    rw [← (Canonical b a).mp h]
    exact ⟨fun i _ hx => hb.1 i hx.1,fun i _ hx => hb.2 i hx.1⟩
  · exact fun h => ⟨_,(reduce a).symm,h⟩

lemma surj (z : Cell.{u} n d) : ∃ a, mk a = z := by
  rcases z with ⟨z⟩
  exact Quot.inductionOn z (fun a => ⟨a,rfl⟩)

lemma liftFlag (f : m ⟶ n) (a : PQ.Flag n d)
    (h : ∀ i, a.sets i ⊆ Set.range f.toOrderHom) :
    ∃ b, Specs.JointFoundations.FND08.PQ.push b f = a := by
  obtain ⟨j,hj⟩ := a.ne
  obtain ⟨k,hk⟩ := h 0 hj
  refine ⟨⟨fun i => f.toOrderHom ⁻¹' a.sets i,
    fun _ _ l => Set.preimage_mono (a.mono l),⟨k,show f.toOrderHom k ∈ a.sets 0 by rwa [hk]⟩⟩,?_⟩
  exact Specs.JointFoundations.FND08.PQ.Flag.ext (funext fun i => Set.image_preimage_eq_of_subset (h i))

theorem Faces : Specs.JointFoundations.FND08.Wide.Faces.{u} := by
  refine ⟨?_,fun I a => face_iff I a,?_⟩
  · intro m n f hf
    have hr : Function.Injective (revMap f).toOrderHom := by
      intro i j h
      exact Fin.rev_injective (hf (Fin.rev_injective h))
    constructor
    · rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [CategoryTheory.mono_iff_injective]
      intro x y h
      obtain ⟨a,rfl⟩ := surj x
      obtain ⟨b,rfl⟩ := surj y
      have H := (Canonical (push a f) (push b f)).mp h
      apply (Canonical a b).mpr
      apply Specs.JointFoundations.FND08.Wide.Flag.ext
      · have h₁ := congrArg Specs.JointFoundations.FND08.Wide.Flag.low H
        change Specs.JointFoundations.FND08.PQ.normal (PQ.push _ f) = PQ.normal (PQ.push _ f) at h₁
        rw [PQ.normal_push f hf,PQ.normal_push f hf] at h₁
        apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext i
        exact Set.image_injective.mpr hf (congrArg (fun w => Specs.JointFoundations.FND08.PQ.Flag.sets w i) h₁)
      · have h₂ := congrArg Specs.JointFoundations.FND08.Wide.Flag.high H
        change Specs.JointFoundations.FND08.PQ.normal (PQ.push _ (revMap f)) = PQ.normal (PQ.push _ (revMap f)) at h₂
        rw [PQ.normal_push _ hr,PQ.normal_push _ hr] at h₂
        apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext i
        exact Set.image_injective.mpr hr (congrArg (fun w => Specs.JointFoundations.FND08.PQ.Flag.sets w i) h₂)
    · intro d z
      constructor
      · rintro ⟨w,rfl⟩
        obtain ⟨a,rfl⟩ := surj w
        refine ⟨push a f,rfl,fun i => Set.image_subset_range _ _,?_⟩
        rintro i _ ⟨p,_,rfl⟩
        exact ⟨p.rev,(Fin.rev_rev _).symm⟩
      · rintro ⟨a,rfl,h⟩
        obtain ⟨b,hb⟩ := liftFlag f a.low h.1
        obtain ⟨c,hc⟩ := liftFlag (revMap f) a.high (by
          intro i p hp
          obtain ⟨q,hq⟩ := h.2 i hp
          refine ⟨q.rev,?_⟩
          change (f.toOrderHom q.rev.rev).rev = p
          rw [Fin.rev_rev,hq,Fin.rev_rev])
        have H : ∀ i j p q, p ∈ b.sets i → q ∈ c.sets j → p ≤ q.rev := by
          intro i j p q hp hq
          apply (f.toOrderHom.monotone.strictMono_of_injective hf).le_iff_le.mp
          have t := a.chain i j (f.toOrderHom p) ((f.toOrderHom q.rev).rev)
            (by rw [← hb];exact ⟨p,hp,rfl⟩) (by rw [← hc];exact ⟨q,hq,rfl⟩)
          rwa [Fin.rev_rev] at t
        exact ⟨mk ⟨b,c,H⟩,congrArg mk (Specs.JointFoundations.FND08.Wide.Flag.ext (x := push ⟨b,c,H⟩ f) hb hc)⟩
  · intro n d I J z
    obtain ⟨a,rfl⟩ := surj z
    rw [face_iff,face_iff,face_iff]
    simp only [Supported,Set.preimage_inter,Set.subset_inter_iff,forall_and]
    tauto

variable {A : Type v} [S : SimplicialCategory.{u} A] {a b : A}
variable {i j t : V k}
def cone (c : V k →o V n) (r : V k →o Fin 2) : k ⟶ cat n ⦋0⦌ :=
  SimplexCategory.Hom.mk ⟨fun p => pinchOrder n (c p) (r p),
    fun _ _ h => pinch_mono (c.monotone h) (r.monotone h)⟩

theorem Comparison : Specs.JointFoundations.FND08.Wide.Comparison.{u,v} := by
  intro A S a b n z g h k c r i j hi hj d w
  let f := cone c r
  have l : f.toOrderHom i = PQ.L n (c i) := ite_eq_left hi
  have s : f.toOrderHom j = PQ.T n := ite_eq_right (by omega : r j ≠ 0)
  let y := ((action f).map i j).app (op d) w
  let v := PQ.changeEnds l s y
  have eq : PQ.strip (c i) v = (trace c r hi hj w).low := by
    apply Specs.JointFoundations.FND08.PQ.Flag.ext
    funext u
    ext p
    change PQ.L n p ∈ ((PQ.changeEnds l s y).obj u).down.val ↔ _
    erw [PQ.endsSets l s y u]
    change PQ.L n p ∈ f.toOrderHom '' (w.obj u).down.val ↔
      p ∈ c '' {q | q ∈ (w.obj u).down.val ∧ r q = 0}
    constructor
    · rintro ⟨q,hq,e⟩
      change pinchOrder n (c q) (r q) = _ at e
      unfold pinchOrder at e
      split at e
      · rename_i hr
        exact ⟨q,⟨hq,hr⟩,PQ.lower_inj e⟩
      · exact ((PQ.ltT p).ne e.symm).elim
    · rintro ⟨q,⟨hq,hr⟩,rfl⟩
      exact ⟨q,hq,ite_eq_left hr⟩
  have E : dataOf ((RightPinch (PQ.vertex a) (PQ.vertex b)).app (op n) z) c r =
      comp (action f) (PQ.dataOf z) := by
    change z.val.app (op k) (stdSimplex.objEquiv.symm f) =
      (CoherentNerve A).map f.op (SSet.yonedaEquiv z.val)
    exact (congrArg (fun g : stdSimplex.obj (cat n ⦋0⦌) ⟶ CoherentNerve A => g.app (op k) (stdSimplex.objEquiv.symm f))
      (SSet.yonedaEquiv.symm_apply_apply z.val)).symm
  rw [E]
  have H := h (c i) d v
  rw [eq] at H
  exact (PQ.endsMap (PQ.dataOf z) l s y).trans H

variable (z : (M a b).obj (op n)) (c : V k →o V n) (r : V k →o Fin 2)
lemma pre (f : l ⟶ k) :
    dataOf z (c.comp f.toOrderHom) (r.comp f.toOrderHom) =
    comp (action f) (dataOf z c r) :=
  by
    let Z : stdSimplex.obj n ⊗ Δ[1] ⟶ CoherentNerve A := z.val
    exact congrArg (fun h : (stdSimplex.obj n ⊗ Δ[1]).obj (op k) ⟶ (CoherentNerve A).obj (op l) => h (stdSimplex.objMk c,stdSimplex.objMk r)) (Z.naturality f.op)

def color (a b : A) (p : Fin 2) := if p = 0 then a else b

lemma row (p : Fin 2) : dataOf z c (OrderHom.const _ p) = PQ.constant (color a b p) k := by
  have H : SSet.ι₀ ≫ z.val = SSet.const (PQ.vertex a) ∧
    SSet.ι₁ ≫ z.val = SSet.const (PQ.vertex b) := z.property
  fin_cases p
  · exact ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (op k)) H.1)
      (stdSimplex.objMk c)
  · exact ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f (op k)) H.2)
      (stdSimplex.objMk c)

lemma objEq (i : V k) : (dataOf z c r).obj i = color a b (r i) := by
  let f : k ⟶ k := SimplexCategory.Hom.mk (OrderHom.const _ i)
  have h : comp (action f) (dataOf z c r) = PQ.constant (color a b (r i)) k :=
    (pre z c r f).symm.trans (row z (c.comp f.toOrderHom) (r i))
  exact congrArg (fun F : SimplicialFunctor (V k) A => F.obj i) h

lemma mapEq {F G : SimplicialFunctor (V k) A} (h : F = G) (w : Path.{u} i j d) :
    HEq ((F.map i j).app (op d) w) ((G.map i j).app (op d) w) := by cases h;rfl

lemma restrictMap (w : Path.{u} i j d) (f : k ⟶ k)
    (hf : ∀ t p, p ∈ (w.obj t).down.val → f.toOrderHom p = p) :
    HEq (((dataOf z c r).map i j).app (op d) w)
      (((dataOf z (c.comp f.toOrderHom) (r.comp f.toOrderHom)).map i j).app (op d) w) := by
  rw [pre]
  let y : Path.{u} (f.toOrderHom i) (f.toOrderHom j) d := ((action f).map i j).app (op d) w
  have hi := hf 0 i (w.obj 0).down.property.1
  have hj := hf 0 j (w.obj 0).down.property.2.1
  have e : PQ.changeEnds hi hj y = w := by
    apply PQ.chainEq
    intro t
    erw [PQ.endsSets hi hj y t]
    exact (Set.image_congr (show Set.EqOn f.toOrderHom id (w.obj t).down.val from fun p hp => hf t p hp)).trans (Set.image_id _)
  have h := PQ.endsMap (dataOf z c r) hi hj y
  rw [e] at h
  exact h.symm

lemma rowUnit (w : Path.{u} i j d) (h : r i = r j) :
    HEq (((dataOf z c r).map i j).app (op d) w) (PQ.unit (color a b (r i)) (op d)) := by
  let f : k ⟶ k := SimplexCategory.Hom.mk
    ⟨fun p => max i (min j p), fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)⟩
  have he : r.comp f.toOrderHom = OrderHom.const _ (r i) := by
    ext p
    apply le_antisymm
    · change r (max i (min j p)) ≤ r i
      rw [h]
      exact r.monotone (max_le (PQ.ordered w) (min_le_left _ _))
    exact r.monotone (le_max_left _ _)
  refine (restrictMap z c r w f ?_).trans ?_
  · intro t p hp
    obtain ⟨l,u⟩ := (w.obj t).down.property.2.2 hp
    exact (congrArg (max i) (min_eq_right u)).trans (max_eq_right l)
  rw [he,row]
  rfl

theorem Functorial : Specs.JointFoundations.FND08.Wide.Functorial.{u,v} := by
  intro A B S U F a b n z g h
  have H : SSet.ι₀ ≫ z.val = SSet.const (PQ.vertex a) ∧
    SSet.ι₁ ≫ z.val = SSet.const (PQ.vertex b) := z.property
  refine ⟨⟨z.val ≫ CoherentNerveMap F,?_,?_⟩,rfl,?_⟩
  · erw [← Category.assoc,H.1,const_comp]
    exact congrArg SSet.const (PQ.constant_post F a ⦋0⦌)
  · erw [← Category.assoc,H.2,const_comp]
    exact congrArg SSet.const (PQ.constant_post F b ⦋0⦌)
  intro k c r i j hi hj d w
  exact PQ.post_heq F ((objEq z c r i).trans (by rw [hi];rfl))
    ((objEq z c r j).trans (by rw [hj];rfl)) (h c r hi hj w)

lemma joinLow (hi : r i = 0) (hj : r j = 0) (ht : r t = 1)
    (x : Path.{u} i j d) (y : Path.{u} j t d) :
    mk.{u} (trace c r hi ht ((mul i j t).app (op d) (y,x))) = mk (trace c r hj ht y) := by
  apply congrArg ULift.up
  apply Quot.sound
  constructor
  · apply congrArg ULift.up
    apply Quot.sound
    refine ⟨c j,⟨j,⟨Or.inr (y.obj 0).down.property.1,hj⟩,rfl⟩,
      ⟨j,⟨(y.obj 0).down.property.1,hj⟩,rfl⟩,?_⟩
    intro s p hp
    constructor
    · rintro ⟨q,⟨hq,hr⟩,rfl⟩
      change q ∈ (x.obj s).down.val ∪ (y.obj s).down.val at hq
      rcases hq with h|h
      · exact ⟨j,⟨(y.obj s).down.property.1,hj⟩,le_antisymm hp
          (c.monotone ((x.obj s).down.property.2.2 h).2)⟩
      exact ⟨q,⟨h,hr⟩,rfl⟩
    · rintro ⟨q,⟨h,hr⟩,rfl⟩
      exact ⟨q,⟨Or.inr h,hr⟩,rfl⟩
  · apply congrArg Specs.JointFoundations.FND08.PQ.mk
    apply Specs.JointFoundations.FND08.PQ.Flag.ext
    funext s
    ext p
    constructor
    · rintro ⟨q,⟨hq,hr⟩,rfl⟩
      change q ∈ (x.obj s).down.val ∪ (y.obj s).down.val at hq
      rcases hq with h|h
      · have := r.monotone ((x.obj s).down.property.2.2 h).2
        omega
      exact ⟨q,⟨h,hr⟩,rfl⟩
    · rintro ⟨q,⟨h,hr⟩,rfl⟩
      exact ⟨q,⟨Or.inr h,hr⟩,rfl⟩

lemma joinHigh (hi : r i = 0) (hj : r j = 1) (ht : r t = 1)
    (x : Path.{u} i j d) (y : Path.{u} j t d) :
    mk.{u} (trace c r hi ht ((mul i j t).app (op d) (y,x))) = mk (trace c r hi hj x) := by
  apply congrArg ULift.up
  apply Quot.sound
  constructor
  · apply congrArg Specs.JointFoundations.FND08.PQ.mk
    apply Specs.JointFoundations.FND08.PQ.Flag.ext
    funext s
    ext p
    constructor
    · rintro ⟨q,⟨hq,hr⟩,rfl⟩
      change q ∈ (x.obj s).down.val ∪ (y.obj s).down.val at hq
      rcases hq with h|h
      · exact ⟨q,⟨h,hr⟩,rfl⟩
      have := r.monotone ((y.obj s).down.property.2.2 h).1
      omega
    · rintro ⟨q,⟨h,hr⟩,rfl⟩
      exact ⟨q,⟨Or.inl h,hr⟩,rfl⟩
  · apply congrArg ULift.up
    apply Quot.sound
    refine ⟨(c j).rev,⟨j,⟨Or.inl (x.obj 0).down.property.2.1,hj⟩,rfl⟩,
      ⟨j,⟨(x.obj 0).down.property.2.1,hj⟩,rfl⟩,?_⟩
    intro s p hp
    constructor
    · rintro ⟨q,⟨hq,hr⟩,rfl⟩
      change q ∈ (x.obj s).down.val ∪ (y.obj s).down.val at hq
      rcases hq with h|h
      · exact ⟨q,⟨h,hr⟩,rfl⟩
      exact ⟨j,⟨(x.obj s).down.property.2.1,hj⟩,le_antisymm hp
        (Fin.rev_le_rev.mpr (c.monotone ((y.obj s).down.property.2.2 h).1))⟩
    · rintro ⟨q,⟨h,hr⟩,rfl⟩
      exact ⟨q,⟨Or.inl h,hr⟩,rfl⟩

def restrictW (hi : r i = 0) (hj : r j = 1) : hom.{u} i j ⟶ W.obj n where
  app _ := ↾fun w => mk (trace c r hi hj w)
  naturality _ _ _ := rfl

variable (g : W.obj n ⟶ S.Hom a b)
include g in
lemma rawExists (i j : V k) :
    ∃ f : hom i j ⟶ S.Hom (color a b (r i)) (color a b (r j)),
      ∀ d (w : Path.{u} i j d),
      (r i = r j → HEq (f.app (op d) w) (PQ.unit (color a b (r i)) (op d))) ∧
      (∀ (hi : r i = 0) (hj : r j = 1),
        HEq (f.app (op d) w) (g.app (op d) (mk (trace c r hi hj w)))) := by
  by_cases e : r i = r j
  · exact ⟨PQ.retype rfl (congrArg (color a b) e) (PQ.trivialMap _ _),
      fun d w => ⟨fun _ => (PQ.retype_app _ _ _ w).symm,fun hi hj => by omega⟩⟩
  by_cases h : i ≤ j
  · have := r.monotone h
    have hi : r i = 0 := by omega
    have hj : r j = 1 := by omega
    have p : a = color a b (r i) := by rw [hi];rfl
    have q : b = color a b (r j) := by rw [hj];rfl
    exact ⟨PQ.retype p q (restrictW c r hi hj ≫ g),fun d w =>
      ⟨fun l => (e l).elim,fun _ _ => (PQ.retype_app p q (restrictW c r hi hj ≫ g) w).symm⟩⟩
  exact ⟨{app _ := ↾fun w => (h (PQ.ordered w)).elim
          naturality := by intro d e f; apply ConcreteCategory.hom_ext;intro w;exact (h (PQ.ordered w)).elim},
    fun _ w => (h (PQ.ordered w)).elim⟩

def raw (i j : V k) := (rawExists c r g i j).choose

lemma rawSame (w : Path.{u} i j d) (e : r i = r j) :
    HEq ((raw c r g i j).app (op d) w) (PQ.unit (color a b (r i)) (op d)) :=
  ((rawExists c r g i j).choose_spec d w).1 e

lemma rawCross (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) :
    HEq ((raw c r g i j).app (op d) w) (g.app (op d) (mk (trace c r hi hj w))) :=
  ((rawExists c r g i j).choose_spec d w).2 hi hj

lemma rawComp (x : Path.{u} i j d) (y : Path.{u} j t d) :
    (raw c r g i t).app (op d) ((mul i j t).app (op d) (y,x)) =
    (S.comp _ _ _).app (op d) ((raw c r g j t).app (op d) y,(raw c r g i j).app (op d) x) := by
  have h := r.monotone (PQ.ordered x)
  have l := r.monotone (PQ.ordered y)
  by_cases e : r i = r t
  · have p : r i = r j := by omega
    exact PQ.byComp rfl (congrArg (color a b) p.symm) (congrArg (color a b) e.symm)
      (rawSame c r g x p) ((rawSame c r g y (by omega)).trans
        (PQ.unit_heq (congrArg (color a b) p.symm))) (rawSame c r g _ e) (PQ.unit_comp _ _ _ _).symm
  have hi : r i = 0 := by omega
  have ht : r t = 1 := by omega
  have pi : color a b (r i) = a := by rw [hi];rfl
  have pt : color a b (r t) = b := by rw [ht];rfl
  by_cases hj : r j = 0
  · have pj : color a b (r j) = a := by rw [hj];rfl
    refine PQ.byComp pi pj pt ((rawSame c r g x (by omega)).trans (PQ.unit_heq pi))
      (rawCross c r g hj ht y) (rawCross c r g hi ht _) ?_
    rw [joinLow c r hi hj ht,PQ.unit_comp]
  · have hj' : r j = 1 := by omega
    have pj : color a b (r j) = b := by rw [hj'];rfl
    refine PQ.byComp pi pj pt (rawCross c r g hi hj' x)
      ((rawSame c r g y (by omega)).trans (PQ.unit_heq pj)) (rawCross c r g hi ht _) ?_
    rw [joinHigh c r hi hj' ht,PQ.compUnit]

def assemble : SimplicialFunctor (V k) A where
  obj i := color a b (r i)
  map := raw c r g
  map_id i := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact eq_of_heq (rawSame c r g ((one i).app d x) rfl)
  map_comp i j t := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨y,x⟩
    exact rawComp c r g x y

lemma tracePre (f : l ⟶ k) {p q : V l} (hp : r (f.toOrderHom p) = 0)
    (hq : r (f.toOrderHom q) = 1) (w : Path.{u} p q d) :
    trace (c.comp f.toOrderHom) (r.comp f.toOrderHom) (i := p) (j := q) hp hq w =
      trace c r hp hq (((action f).map p q).app (op d) w) := by
  apply Specs.JointFoundations.FND08.Wide.Flag.ext <;>
    apply Specs.JointFoundations.FND08.PQ.Flag.ext <;> funext s <;> ext x <;> constructor
  all_goals first
    | (rintro ⟨a,⟨ha,hr⟩,rfl⟩; exact ⟨_,⟨⟨a,ha,rfl⟩,hr⟩,rfl⟩)
    | (rintro ⟨a,⟨⟨p,hp,rfl⟩,hr⟩,rfl⟩; exact ⟨p,⟨hp,hr⟩,rfl⟩)

lemma assemblePre (f : l ⟶ k) :
    assemble (c.comp f.toOrderHom) (r.comp f.toOrderHom) g =
    comp (action f) (assemble c r g) := by
  refine PQ.mapExt ?_ ?_
  · intro; rfl
  intro p q d w
  let y := ((action f).map p q).app (op d) w
  by_cases e : r (f.toOrderHom p) = r (f.toOrderHom q)
  · exact (rawSame (c.comp f.toOrderHom) (r.comp f.toOrderHom) g w e).trans (rawSame c r g y e).symm
  have := r.monotone (f.toOrderHom.monotone (PQ.ordered w))
  have hp : r (f.toOrderHom p) = 0 := by omega
  have hq : r (f.toOrderHom q) = 1 := by omega
  have h := rawCross (c.comp f.toOrderHom) (r.comp f.toOrderHom) g hp hq w
  rw [tracePre] at h
  exact h.trans (rawCross c r g hp hq y).symm

lemma assembleRow (p : Fin 2) :
    assemble c (OrderHom.const _ p) g = PQ.constant (color a b p) k := by
  refine PQ.mapExt ?_ ?_
  · intro; rfl
  intro i j d w
  exact rawSame c (OrderHom.const _ p) g w rfl

def pack : (M a b).obj (op n) := by
  let Z : stdSimplex.obj n ⊗ Δ[1] ⟶ CoherentNerve A := {
    app _ := ↾fun x => assemble (stdSimplex.objEquiv x.1).toOrderHom
      (stdSimplex.objEquiv x.2).toOrderHom g
    naturality := by
      intro i j f
      apply ConcreteCategory.hom_ext
      rintro ⟨x,y⟩
      exact assemblePre (stdSimplex.objEquiv x).toOrderHom (stdSimplex.objEquiv y).toOrderHom g f.unop }
  refine ⟨Z,?_,?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact assembleRow (stdSimplex.objEquiv x).toOrderHom g 0
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact assembleRow (stdSimplex.objEquiv x).toOrderHom g 1

lemma packMatches : Matches (pack g) g := by
  intro k c r i j hi hj d w
  exact rawCross c r g hi hj w

lemma uniqueM (h : Matches z g) : z = pack g := by
  apply Subtype.ext
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
  rintro ⟨x,y⟩
  let c := (stdSimplex.objEquiv x).toOrderHom
  let r : V d.unop →o Fin 2 := (stdSimplex.objEquiv y).toOrderHom
  change dataOf z c r = assemble c r g
  apply PQ.mapExt (objEq z c r)
  intro i j e w
  by_cases l : r i = r j
  · exact (rowUnit z c r w l).trans (rawSame c r g w l).symm
  have := r.monotone (PQ.ordered w)
  have hi : r i = 0 := by omega
  have hj : r j = 1 := by omega
  exact (h c r hi hj w).trans (rawCross c r g hi hj w).symm

abbrev D (n : SimplexCategory) := cat n n
abbrev bot (p : V n) := (left n n).toOrderHom p
abbrev top (p : V n) := (right n n).toOrderHom p.rev
lemma bt (p q : V n) : bot p < top q := by
  change p.val < n.len + 1 + q.rev.val
  omega
lemma tt (p q : V n) : top p ≤ top q ↔ q ≤ p := by
  change n.len + 1 + p.rev.val ≤ n.len + 1 + q.rev.val ↔ _
  rw [Nat.add_le_add_iff_left,← Fin.le_def, Fin.rev_le_rev]

def code (p : V n) (s : Fin 2) : V (D n) := if s = 0 then bot p else top p.rev
lemma codeMono {p q : V n} {s t : Fin 2} (hp : p ≤ q) (hs : s ≤ t) :
    code p s ≤ code q t := by
  unfold code
  split <;> split
  · exact hp
  · exact (bt _ _).le
  · omega
  · exact (tt _ _).mpr (Fin.rev_le_rev.mpr hp)

def encode : k ⟶ D n := SimplexCategory.Hom.mk
  ⟨fun i => code (c i) (r i), fun _ _ h => codeMono (c.monotone h) (r.monotone h)⟩

variable (x : Flag n d)
def entries (s : V d) := bot '' x.low.sets s ∪ top '' x.high.sets s
abbrev start (x : Flag n d) := bot (PQ.peak x.low 0)
abbrev stop (x : Flag n d) := top (PQ.peak x.high 0)

lemma entryMono : Monotone (entries x) := fun _ _ h =>
  Set.union_subset_union (Set.image_mono (x.low.mono h)) (Set.image_mono (x.high.mono h))

lemma startMem (s : V d) : start x ∈ entries x s :=
  Or.inl ⟨_,PQ.first x.low s (PQ.greatest x.low 0).1,rfl⟩
lemma stopMem (s : V d) : stop x ∈ entries x s :=
  Or.inr ⟨_,PQ.first x.high s (PQ.greatest x.high 0).1,rfl⟩

def corePath : Path.{u} (start x) (stop x) d where
  obj s := ⟨⟨entries x s ∩ Set.Icc (start x) (stop x),
    ⟨startMem x s,le_rfl,(bt _ _).le⟩,⟨stopMem x s,(bt _ _).le,le_rfl⟩,Set.inter_subset_right⟩⟩
  map f := homOfLE (Set.inter_subset_inter (entryMono x (leOfHom f)) (Set.Subset.refl _))

lemma entriesNormal (s : V d) :
    entries (normal x) s = entries x s ∩ Set.Icc (start x) (stop x) := by
  ext y
  constructor
  · rintro (⟨p,⟨h,l⟩,rfl⟩|⟨p,⟨h,l⟩,rfl⟩)
    · exact ⟨Or.inl ⟨p,h,rfl⟩,l,(bt _ _).le⟩
    exact ⟨Or.inr ⟨p,h,rfl⟩,(bt _ _).le,(tt _ _).mpr l⟩
  · rintro ⟨⟨p,h,rfl⟩|⟨p,h,rfl⟩,l,u⟩
    · exact Or.inl ⟨p,⟨h,l⟩,rfl⟩
    exact Or.inr ⟨p,⟨h,(tt _ _).mp u⟩,rfl⟩

lemma encodeSets (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) (s : V d) :
    (encode c r).toOrderHom '' (w.obj s).down.val = entries (trace c r hi hj w) s := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    by_cases h : r q = 0
    · exact Or.inl ⟨_,⟨q,⟨hq,h⟩,rfl⟩,(ite_eq_left h).symm⟩
    exact Or.inr ⟨_,⟨q,⟨hq,by omega⟩,rfl⟩,(ite_eq_right h).symm⟩
  · rintro (⟨_,⟨q,⟨hq,h⟩,rfl⟩,rfl⟩|⟨_,⟨q,⟨hq,h⟩,rfl⟩,rfl⟩)
    · exact ⟨q,hq,ite_eq_left h⟩
    exact ⟨q,hq,ite_eq_right (by omega : r q ≠ 0)⟩


def rows (n : SimplexCategory) : V (D n) →o Fin 2 where
  toFun p := if p.val < n.len + 1 then 0 else 1
  monotone' := by
    intro p q h
    dsimp
    change p.val ≤ q.val at h
    split <;> split <;> omega

@[simp] lemma rowBot (p : V n) : rows n (bot p) = 0 := ite_eq_left p.isLt
@[simp] lemma rowTop (p : V n) : rows n (top p) = 1 :=
  ite_eq_right (by change ¬ n.len + 1 + p.rev.val < n.len + 1;omega)

def grid : V (D n) →o V n := by
  classical
  let f (y : V (D n)) := Finset.univ.filter fun p : V n =>
    (p ∈ x.low.sets ⊤ ∧ bot p ≤ y) ∨ (p.rev ∈ x.high.sets ⊤ ∧ top p.rev ≤ y)
  exact ⟨fun y => (f y).sup id, by
    intro p q h
    apply Finset.sup_le
    intro t ht
    apply Finset.le_sup (b := t)
    simp only [f,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
    exact ht.imp (fun a => ⟨a.1,a.2.trans h⟩) (fun a => ⟨a.1,a.2.trans h⟩)⟩

lemma gridBot {p : V n} {s : V d} (h : p ∈ x.low.sets s) : grid x (bot p) = p := by
  classical
  dsimp [grid]
  apply le_antisymm
  · refine Finset.sup_le (f := @id (V n)) ?_
    intro q hq
    rw [Finset.mem_filter] at hq
    exact hq.2.elim (fun a => a.2) (fun a => ((bt _ _).not_ge a.2).elim)
  · apply Finset.le_sup (b := p) (f := id)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨x.low.mono le_top h,le_rfl⟩⟩

lemma gridTop {p : V n} {s : V d} (h : p ∈ x.high.sets s) : grid x (top p) = p.rev := by
  classical
  dsimp [grid]
  apply le_antisymm
  · refine Finset.sup_le (f := @id (V n)) ?_
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with l|l
    · exact x.chain _ _ _ _ l.1 h
    simpa using Fin.rev_le_rev.mpr ((tt _ _).mp l.2)
  · apply Finset.le_sup (b := p.rev) (f := id)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inr ?_⟩
    rw [Fin.rev_rev]
    exact ⟨x.high.mono le_top h,le_rfl⟩

lemma traceCore :
    trace (grid x) (rows n) (i := start x) (j := stop x) (rowBot _) (rowTop _) (corePath.{u} x) =
      normal x := by
  apply Specs.JointFoundations.FND08.Wide.Flag.ext <;>
    apply Specs.JointFoundations.FND08.PQ.Flag.ext <;> funext s <;> ext p <;> constructor
  · rintro ⟨q,⟨hq,hr⟩,rfl⟩
    change q ∈ entries x s ∩ Set.Icc _ _ at hq
    rw [← entriesNormal] at hq
    rcases hq with ⟨q,h,rfl⟩|⟨q,h,rfl⟩
    · rwa [gridBot x (s := s) h.1]
    simp at hr
  · intro h
    refine ⟨bot p,⟨?_,rowBot _⟩,gridBot x (s := s) h.1⟩
    change bot p ∈ entries x s ∩ Set.Icc (start x) (stop x)
    rw [← entriesNormal]
    exact Or.inl ⟨p,h,rfl⟩
  · rintro ⟨q,⟨hq,hr⟩,rfl⟩
    change q ∈ entries x s ∩ Set.Icc _ _ at hq
    rw [← entriesNormal] at hq
    rcases hq with ⟨q,h,rfl⟩|⟨q,h,rfl⟩
    · simp at hr
    dsimp only
    rwa [gridTop x (s := s) h.1,Fin.rev_rev]
  · intro h
    refine ⟨top p,⟨?_,rowTop _⟩,(congrArg Fin.rev (gridTop x (s := s) h.1)).trans (Fin.rev_rev _)⟩
    change top p ∈ entries x s ∩ Set.Icc (start x) (stop x)
    rw [← entriesNormal]
    exact Or.inr ⟨p,h,rfl⟩

lemma agree (c' : V k →o V n) (r' : V k →o Fin 2) (w : Path.{u} i j d)
    (h : ∀ s p, p ∈ (w.obj s).down.val → c p = c' p ∧ r p = r' p) :
    HEq (((dataOf z c r).map i j).app (op d) w) (((dataOf z c' r').map i j).app (op d) w) := by
  classical
  let f (p : V k) : Set (V k) := Set.ofPred (fun q => q ∈ (w.obj ⊤).down.val ∧ q ≤ p) ∪ {i}
  have ne (p) : (f p).Nonempty := ⟨i,Or.inr rfl⟩
  choose g hg using fun p => Set.exists_max_image (f p) id (Set.toFinite _) (ne p)
  let a : k ⟶ k := SimplexCategory.Hom.mk ⟨g, by
    intro p q hp
    apply (hg q).2 (g p)
    exact (hg p).1.imp (fun l => ⟨l.1,l.2.trans hp⟩) id⟩
  have ha (s : V d) (p) (hp : p ∈ (w.obj s).down.val) : a.toOrderHom p = p := by
    have u := leOfHom (w.map (homOfLE (show s ≤ ⊤ from le_top)))
    apply le_antisymm _ ((hg p).2 p (Or.inl ⟨u hp,le_rfl⟩))
    rcases (hg p).1 with l|l
    · exact l.2
    exact le_trans (le_of_eq (show g p = i from l)) ((w.obj s).down.property.2.2 hp).1
  have H (p) : c (a.toOrderHom p) = c' (a.toOrderHom p) ∧ r (a.toOrderHom p) = r' (a.toOrderHom p) := by
    apply h ⊤
    rcases (hg p).1 with l|l
    · exact l.1
    change g p ∈ _
    rw [show g p = i from l]
    exact (w.obj ⊤).down.property.1
  refine (restrictMap z c r w a ha).trans (HEq.trans ?_ (restrictMap z c' r' w a ha).symm)
  rw [show c.comp a.toOrderHom = c'.comp a.toOrderHom from by ext p : 2; exact (H p).1,
      show r.comp a.toOrderHom = r'.comp a.toOrderHom from by ext p : 2; exact (H p).2]

lemma onGrid (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) :
    HEq (((dataOf z c r).map i j).app (op d) w)
      (((dataOf z (grid (trace c r hi hj w)) (rows n)).map
        ((encode c r).toOrderHom i) ((encode c r).toOrderHom j)).app (op d)
          (((action (encode c r)).map i j).app (op d) w)) := by
  let x := trace c r hi hj w
  let f := encode c r
  refine (agree z c r ((grid x).comp f.toOrderHom) ((rows n).comp f.toOrderHom) w ?_).trans
    (mapEq (pre z (grid x) (rows n) f) w)
  intro s p hp
  change c p = grid x (code (c p) (r p)) ∧ r p = rows n (code (c p) (r p))
  by_cases h : r p = 0
  · rw [h,code,ite_eq_left rfl,rowBot]
    exact ⟨(gridBot x (s := s) ⟨p,⟨hp,h⟩,rfl⟩).symm,rfl⟩
  have e : r p = 1 := by omega
  rw [e,code,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),rowTop,
    gridTop x (s := s) (p := (c p).rev) ⟨p,⟨hp,e⟩,rfl⟩,Fin.rev_rev]
  exact ⟨rfl,rfl⟩

lemma evalLow (hi : r i = 0) (hj : r j = 0) (ht : r t = 1)
    (x : Path.{u} i j d) (y : Path.{u} j t d) :
    HEq (((dataOf z c r).map i t).app (op d) ((mul i j t).app (op d) (y,x)))
      (((dataOf z c r).map j t).app (op d) y) := by
  let F := dataOf z c r
  have pi : F.obj i = a := (objEq z c r i).trans (by rw [hi];rfl)
  have pj : F.obj j = a := (objEq z c r j).trans (by rw [hj];rfl)
  have pt : F.obj t = b := (objEq z c r t).trans (by rw [ht];rfl)
  refine (PQ.ev_heq F pi pt _).trans (HEq.trans ?_ (PQ.ev_heq F pj pt y).symm)
  have u : (PQ.ev F pi pj).app (op d) x = PQ.unit a (op d) := eq_of_heq
    ((PQ.ev_heq F pi pj x).symm.trans ((rowUnit z c r x (hi.trans hj.symm)).trans
      (PQ.unit_heq (by rw [hi];rfl))))
  rw [PQ.ev_comp F pi pj pt x y,u,PQ.unit_comp]

lemma evalHigh (hi : r i = 0) (hj : r j = 1) (ht : r t = 1)
    (x : Path.{u} i j d) (y : Path.{u} j t d) :
    HEq (((dataOf z c r).map i t).app (op d) ((mul i j t).app (op d) (y,x)))
      (((dataOf z c r).map i j).app (op d) x) := by
  let F := dataOf z c r
  have pi : F.obj i = a := (objEq z c r i).trans (by rw [hi];rfl)
  have pj : F.obj j = b := (objEq z c r j).trans (by rw [hj];rfl)
  have pt : F.obj t = b := (objEq z c r t).trans (by rw [ht];rfl)
  refine (PQ.ev_heq F pi pt _).trans (HEq.trans ?_ (PQ.ev_heq F pi pj x).symm)
  have u : (PQ.ev F pj pt).app (op d) y = PQ.unit b (op d) := eq_of_heq
    ((PQ.ev_heq F pj pt y).symm.trans ((rowUnit z c r y (hj.trans ht.symm)).trans
      (PQ.unit_heq (by rw [hj];rfl))))
  rw [PQ.ev_comp F pi pj pt x y,u,PQ.compUnit]

lemma trim {p q : V (D n)} (hp : rows n p = 0) (hq : rows n q = 1)
    (w : Path.{u} p q d) (hw : ∀ s, (w.obj s).down.val = entries x s) :
    HEq (((dataOf z (grid x) (rows n)).map p q).app (op d) w)
      (((dataOf z (grid x) (rows n)).map (start x) (stop x)).app (op d) (corePath x)) := by
  have hs : start x ∈ (w.obj 0).down.val := by rw [hw];exact startMem x _
  obtain ⟨a,b,hab,hb⟩ := PQ.splitChain w (start x) hs
  have hst : start x ≤ stop x := (bt _ _).le
  have ht : stop x ∈ (b.obj 0).down.val := (hb 0 _ hst).mpr (by rw [hw];exact stopMem x _)
  obtain ⟨v,u,hvu,_⟩ := PQ.splitChain b (stop x) ht
  have hv : v = corePath x := by
    apply PQ.chainEq
    intro s
    have e : (v.obj s).down.val ∪ (u.obj s).down.val = (b.obj s).down.val :=
      congrArg (fun y : Path.{u} (start x) q d => (y.obj s).down.val) hvu
    ext y
    change _ ↔ y ∈ entries x s ∩ Set.Icc (start x) (stop x)
    constructor
    · intro h
      have l := (v.obj s).down.property.2.2 h
      rw [Set.mem_inter_iff,← hw,← hb s y l.1,← e]
      exact ⟨Or.inl h,l⟩
    · rintro ⟨h,l,r⟩
      rw [← hw,← hb s y l,← e] at h
      rcases h with h|h
      · exact h
      rw [le_antisymm r ((u.obj s).down.property.2.2 h).1]
      exact (v.obj s).down.property.2.1
  rw [← hab]
  refine (evalLow z _ _ hp (rowBot _) hq a b).trans ?_
  rw [← hvu,hv]
  exact evalHigh z _ _ (rowBot _) (rowTop _) hq _ u

def value : (S.Hom a b).obj (op d) :=
  (PQ.ev (dataOf z (grid x) (rows n))
    ((objEq z _ _ (start x)).trans (by unfold start;rw [rowBot];rfl))
    ((objEq z _ _ (stop x)).trans (by unfold stop;rw [rowTop];rfl))).app (op d) (corePath x)

lemma valEq : HEq (((dataOf z (grid x) (rows n)).map (start x) (stop x)).app (op d) (corePath x))
    (value z x) := PQ.ev_heq _ _ _ _

lemma valNormal : value z x = value z (normal x) := by
  have h := (Canonical _ _).mp (reduce.{0} x)
  have hs : start x = start (normal x) :=
    congrArg bot (Specs.JointFoundations.FND08.PQ.peak_eq _ _ (PQ.relOfEq (PQ.reduce.{0} x.low)) 0)
  have ht : stop x = stop (normal x) :=
    congrArg top (Specs.JointFoundations.FND08.PQ.peak_eq _ _ (PQ.relOfEq (PQ.reduce.{0} x.high)) 0)
  have he : PQ.changeEnds hs ht (corePath.{u} x) = corePath (normal x) := by
    apply PQ.chainEq
    intro s
    erw [PQ.endsSets hs ht (corePath x) s]
    change entries x s ∩ Set.Icc _ _ = entries (normal x) s ∩ Set.Icc _ _
    rw [← entriesNormal x,← entriesNormal (normal x),← h]
  apply eq_of_heq
  refine (valEq z x).symm.trans (HEq.trans ?_ (valEq z (normal x)))
  refine (agree z (grid x) (rows n) (grid (normal x)) (rows n) (corePath x) ?_).trans ?_
  · intro s p hp
    change p ∈ entries x s ∩ Set.Icc (start x) (stop x) at hp
    rw [← entriesNormal] at hp
    refine ⟨?_,rfl⟩
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact (gridBot x (s := s) hq.1).trans (gridBot (normal x) hq).symm
    exact (gridTop x (s := s) hq.1).trans (gridTop (normal x) hq).symm
  have H := PQ.endsMap (dataOf z (grid (normal x)) (rows n)) hs ht (corePath x)
  rw [he] at H
  exact H

def valW (y : Cell.{u} n d) : (S.Hom a b).obj (op d) :=
  Quot.lift (value z) (by
    intro x y h
    have e := (Canonical x y).mp (show mk.{0} x = mk y from congrArg ULift.up (Quot.sound h))
    rw [valNormal z x,valNormal z y,e]) y.down

lemma valTrace (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) :
    HEq (((dataOf z c r).map i j).app (op d) w)
      (valW z (mk (trace c r hi hj w))) := by
  have p : rows n ((encode c r).toOrderHom i) = 0 := by
    change rows n (code (c i) (r i)) = 0
    rw [hi,code,ite_eq_left rfl,rowBot]
  have q : rows n ((encode c r).toOrderHom j) = 1 := by
    change rows n (code (c j) (r j)) = 1
    rw [hj,code,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),rowTop]
  exact (onGrid z c r hi hj w).trans ((trim z _ p q _ (encodeSets c r hi hj w)).trans (valEq z _))

def cross (hi : r i = 0) (hj : r j = 1) : hom i j ⟶ S.Hom a b :=
  PQ.ev (dataOf z c r) ((objEq z c r i).trans (by rw [hi];rfl))
    ((objEq z c r j).trans (by rw [hj];rfl))

lemma valCross (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) :
    valW z (mk (trace c r hi hj w)) = (cross z c r hi hj).app (op d) w :=
  eq_of_heq ((valTrace z c r hi hj w).symm.trans (PQ.ev_heq _ _ _ _))

lemma valNatural (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) (f : e ⟶ d) :
    valW z ((W.obj n).map f.op (mk (trace c r hi hj w))) =
      (S.Hom a b).map f.op (valW z (mk (trace c r hi hj w))) := by
  change valW z (mk (trace c r hi hj ((hom i j).map f.op w))) = _
  rw [valCross,valCross]
  exact (cross z c r hi hj).naturality_apply f.op w

lemma represented : mk.{u} x =
    mk (trace (grid x) (rows n) (i := start x) (j := stop x) (rowBot _) (rowTop _) (corePath.{u} x)) := by
  rw [traceCore]
  exact reduce x

def toW : W.obj n ⟶ S.Hom a b where
  app _ := ↾fun y => valW z y
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x,rfl⟩ := surj y
    rw [represented x]
    exact valNatural z _ _ (rowBot _) (rowTop _) (corePath x) f.unop

lemma matches_iff : toW z = g ↔ Matches z g := by
  constructor
  · rintro rfl k c r i j hi hj d w
    exact valTrace z c r hi hj w
  intro h
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
  obtain ⟨x,rfl⟩ := surj y
  rw [represented x]
  exact eq_of_heq ((valTrace z (grid x) (rows n) (rowBot _) (rowTop _) (corePath x)).symm.trans
    (h _ _ (rowBot _) (rowTop _) (corePath x)))

lemma tracePush (f : n ⟶ m) (hi : r i = 0) (hj : r j = 1) (w : Path.{u} i j d) :
    trace (f.toOrderHom.comp c) r hi hj w = push (trace c r hi hj w) f := by
  apply Specs.JointFoundations.FND08.Wide.Flag.ext
  · apply Specs.JointFoundations.FND08.PQ.Flag.ext
    funext s
    exact (Set.image_image f.toOrderHom c _).symm
  · apply Specs.JointFoundations.FND08.PQ.Flag.ext
    funext s
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨_,⟨q,hq,rfl⟩,?_⟩
      change (f.toOrderHom (c q).rev.rev).rev = (f.toOrderHom (c q)).rev
      rw [Fin.rev_rev]
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      refine ⟨q,hq,?_⟩
      change (f.toOrderHom (c q)).rev = (f.toOrderHom (c q).rev.rev).rev
      rw [Fin.rev_rev]

theorem Identification : Specs.JointFoundations.FND08.Wide.Identification.{u,v} := by
  intro A S a b
  refine ⟨fun n => ⟨toW,pack,fun z => (uniqueM z _ ((matches_iff z _).mp rfl)).symm,
    fun g => (matches_iff _ _).mpr (packMatches g)⟩,fun _ => matches_iff,?_⟩
  intro m n f z
  change toW _ = W.map f ≫ toW z
  apply (matches_iff _ _).mpr
  intro k c r i j hi hj d w
  have h := valTrace z (f.toOrderHom.comp c) r hi hj w
  rw [tracePush] at h
  exact h

end JointFoundations.FND08.Wide
