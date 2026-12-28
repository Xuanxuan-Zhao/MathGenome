import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.PinchedModel

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.PQ
open Specs.JointFoundations.FND08
open Specs.JointFoundations.FND08.PQ HC Blocks
universe u v
variable {n m d e : SimplexCategory}
abbrev Q := Specs.JointFoundations.FND08.PQ.Q.{u}
abbrev proj := Specs.JointFoundations.FND08.PQ.proj.{u}

lemma normal_eq {x y : Flag n d} (h : Rel x y) : normal x = normal y := by
  have he := peak_eq x y h 0
  obtain ⟨r,hx,hy,H⟩ := h
  apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext i; ext j
  change (j ∈ x.sets i ∧ peak x 0 ≤ j) ↔ (j ∈ y.sets i ∧ peak y 0 ≤ j)
  rw [← he]
  exact and_congr_left fun l => H i j (le_trans ((greatest x 0).2 hx) l)

lemma reduce (a : Flag n d) : mk.{u} a = mk (normal a) := by
  apply congrArg ULift.up
  apply Quot.sound
  exact ⟨_,(greatest a 0).1,⟨(greatest a 0).1,by simp⟩,
    fun i j h => ⟨fun hj => ⟨hj,h⟩,And.left⟩⟩

theorem Canonical : Specs.JointFoundations.FND08.PQ.Canonical.{u} := by
  intro n d x y
  constructor
  · exact fun h => congrArg (fun z : Cell.{u} n d =>
      Quot.lift normal (fun _ _ => normal_eq) z.down) h
  · intro h
    rw [reduce x,reduce y,h]

lemma face_iff (I : Set (V n)) (a : Flag n d) :
    Face I (mk.{u} a) ↔ ∀ i, (normal a).sets i ⊆ I := by
  constructor
  · rintro ⟨b,h,hb⟩
    rw [← (Canonical b a).mp h]
    exact fun i _ hx => hb i hx.1
  · exact fun h => ⟨_,(reduce a).symm,h⟩

lemma surj (z : Cell.{u} n d) : ∃ a, mk a = z := by
  rcases z with ⟨z⟩
  exact Quot.inductionOn z (fun a => ⟨a,rfl⟩)

lemma normal_push (f : m ⟶ n) (hf : Function.Injective f.toOrderHom) (a : Flag m d) :
    normal (push a f) = push (normal a) f := by
  have h : peak (push a f) 0 = f.toOrderHom (peak a 0) := by
    apply (greatest (push a f) 0).unique
    refine ⟨Set.mem_image_of_mem _ (greatest a 0).1, ?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact f.toOrderHom.monotone ((greatest a 0).2 hb)
  apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext i; ext j
  change (j ∈ f.toOrderHom '' a.sets i ∧ peak (push a f) 0 ≤ j) ↔
    j ∈ f.toOrderHom '' (normal a).sets i
  rw [h]
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,l⟩
    exact ⟨k,⟨hk,(f.toOrderHom.monotone.strictMono_of_injective hf).le_iff_le.mp l⟩,rfl⟩
  · rintro ⟨k,⟨hk,l⟩,rfl⟩
    exact ⟨⟨_,hk,rfl⟩,f.toOrderHom.monotone l⟩

theorem Faces : Specs.JointFoundations.FND08.PQ.Faces.{u} := by
  refine ⟨?_,fun I a => face_iff I a,?_⟩
  · intro m n f hf
    constructor
    · rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [CategoryTheory.mono_iff_injective]
      intro x y h
      obtain ⟨a,rfl⟩ := surj x
      obtain ⟨b,rfl⟩ := surj y
      have H := (Canonical (push a f) (push b f)).mp h
      rw [normal_push f hf,normal_push f hf] at H
      apply (Canonical a b).mpr
      apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext i
      exact Set.image_injective.mpr hf (congrArg (fun w => Specs.JointFoundations.FND08.PQ.Flag.sets w i) H)
    · intro d z
      constructor
      · rintro ⟨w,rfl⟩
        obtain ⟨a,rfl⟩ := surj w
        exact ⟨push a f,rfl,fun i => Set.image_subset_range _ _⟩
      · rintro ⟨a,rfl,h⟩
        obtain ⟨j,hj⟩ := a.ne
        obtain ⟨k,hk⟩ := h 0 hj
        let b : Flag m d := ⟨fun i => f.toOrderHom ⁻¹' a.sets i,
          fun _ _ l => Set.preimage_mono (a.mono l),⟨k,show f.toOrderHom k ∈ a.sets 0 by rwa [hk]⟩⟩
        refine ⟨mk b,?_⟩
        change mk (push b f) = mk a
        exact congrArg mk (Specs.JointFoundations.FND08.PQ.Flag.ext (funext fun i => Set.image_preimage_eq_of_subset (h i)))
  · intro n d I J z
    obtain ⟨a,rfl⟩ := surj z
    rw [face_iff,face_iff,face_iff]
    simp [Set.subset_inter_iff,forall_and]


def H (n : SimplexCategory) : Q.{u}.obj n ⊗ Δ[1] ⟶ Q.obj n where
  app d := ↾fun z => ULift.up (Quot.lift
    (fun a => Quot.mk Rel (mix a (stdSimplex.objEquiv z.2).toOrderHom)) (by
      rintro a b ⟨r,ha,hb,h⟩
      exact Quot.sound ⟨r,Or.inl ha,Or.inl hb,fun i j l => or_congr (h i j l) Iff.rfl⟩)
    z.1.down)
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,t⟩
    obtain ⟨a,rfl⟩ := surj a
    rfl

theorem Contraction : Specs.JointFoundations.FND08.PQ.Contraction.{u} := by
  intro n
  refine ⟨H n,?_,?_,fun a t => rfl⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    obtain ⟨a,rfl⟩ := surj z
    change mk (mix a (OrderHom.const _ 0)) = mk a
    congr 1
    apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext i; ext j
    simp [mix]
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    obtain ⟨a,rfl⟩ := surj z
    change mk (mix a (OrderHom.const _ 1)) = mk (apex n d.unop)
    apply congrArg ULift.up
    apply Quot.sound
    refine ⟨⊤,Or.inr ⟨rfl,rfl⟩,rfl,?_⟩
    intro i j l
    have hj : j = ⊤ := top_unique l
    subst j
    exact iff_of_true (Or.inr ⟨rfl,rfl⟩) rfl

abbrev W (n : SimplexCategory) := V (cat n ⦋0⦌)

lemma ltT (i : V n) : L n i < T n := i.isLt

lemma splitV (i : W n) : (∃ j, i = L n j) ∨ i = T n := by
  by_cases h : i.val < n.len+1
  · exact Or.inl ⟨⟨i,h⟩,rfl⟩
  · right
    have l : i.val < n.len+1+1 := i.isLt
    exact Fin.ext (show i.val = n.len+1 by omega)

lemma lower_inj : Function.Injective (L n) := fun _ _ h => Fin.ext (congrArg (fun t : W n => t.val) h)

abbrev Simp (i j : V n) (d : SimplexCategory) := (hom.{u} i j).obj (op d)

lemma chainEq {i j : V n} {x y : Simp.{u} i j d}
    (h : ∀ k, (x.obj k).down.val = (y.obj k).down.val) : x = y :=
  CategoryTheory.Functor.ext (fun k => ULift.ext (Subtype.ext (h k)))

lemma ordered {i j : V n} (x : Simp.{u} i j d) : i ≤ j :=
  ((x.obj 0).down.property.2.2 (x.obj 0).down.property.1).2

def subchain {i j : V n} (x : Simp.{u} i j d) (p q : V n)
    (hp : p ∈ (x.obj 0).down.val) (hq : q ∈ (x.obj 0).down.val) (l : p ≤ q) :
    Simp.{u} p q d where
  obj k := by
    have h := leOfHom (x.map (homOfLE (Fin.zero_le k)))
    exact ⟨⟨(x.obj k).down.val ∩ Set.Icc p q,⟨h hp,le_rfl,l⟩,
      ⟨h hq,l,le_rfl⟩,Set.inter_subset_right⟩⟩
  map f := by
    have h := leOfHom (x.map f)
    exact homOfLE (Set.inter_subset_inter h (Set.Subset.refl _))

lemma splitChain {i j : V n} (x : Simp.{u} i j d) (r : V n)
    (hr : r ∈ (x.obj 0).down.val) :
    ∃ (y : Simp.{u} i r d) (z : Simp.{u} r j d),
      (mul i r j).app (op d) (z,y) = x ∧
      ∀ k a, r ≤ a → (a ∈ (z.obj k).down.val ↔ a ∈ (x.obj k).down.val) := by
  obtain ⟨h,l⟩ := (x.obj 0).down.property.2.2 hr
  refine ⟨subchain x i r (x.obj 0).down.property.1 hr h,
    subchain x r j hr (x.obj 0).down.property.2.1 l,?_,?_⟩
  · apply chainEq; intro k; ext a
    change ((a ∈ (x.obj k).down.val ∧ a ∈ Set.Icc i r) ∨
      (a ∈ (x.obj k).down.val ∧ a ∈ Set.Icc r j)) ↔ _
    constructor
    · exact fun e => e.elim And.left And.left
    intro ha
    obtain ⟨p,q⟩ := (x.obj k).down.property.2.2 ha
    exact (le_total a r).imp (fun b => ⟨ha,p,b⟩) (fun b => ⟨ha,b,q⟩)
  · exact fun k a ha => ⟨And.left,fun b => ⟨b,ha,((x.obj k).down.property.2.2 b).2⟩⟩

variable {A : Type v} [S : SimplicialCategory.{u} A] {a b : A}
variable {i j k : V n}

def ev (F : SimplicialFunctor (V n) A) {p q : A} (hi : F.obj i = p) (hj : F.obj j = q) :
    hom i j ⟶ S.Hom p q := by subst p q; exact F.map i j

lemma ev_heq (F : SimplicialFunctor (V n) A) {p q : A} (hi : F.obj i = p) (hj : F.obj j = q)
    (x : Simp.{u} i j d) :
    HEq ((F.map i j).app (op d) x) ((ev F hi hj).app (op d) x) := by subst p q; rfl

lemma ev_comp (F : SimplicialFunctor (V n) A) {p q r : A}
    (hi : F.obj i = p) (hj : F.obj j = q) (hk : F.obj k = r)
    (x : Simp.{u} i j d) (y : Simp.{u} j k d) :
    (ev F hi hk).app (op d) ((mul i j k).app (op d) (y,x)) =
    (S.comp p q r).app (op d) ((ev F hj hk).app (op d) y,(ev F hi hj).app (op d) x) := by
  subst p q r
  exact congrArg (fun f : hom j k ⊗ hom i j ⟶ S.Hom (F.obj i) (F.obj k) => f.app (op d) (y,x)) (F.map_comp i j k)

lemma ev_pre {m : SimplexCategory} (f : m ⟶ n) (F : SimplicialFunctor (V n) A)
    {i j : V m} {p q : A} (hi : F.obj (f.toOrderHom i) = p) (hj : F.obj (f.toOrderHom j) = q)
    (x : Simp.{u} i j d) :
    (ev (comp (action f) F) (i := i) (j := j) hi hj).app (op d) x =
    (ev F hi hj).app (op d) (((action f).map i j).app (op d) x) := by
  subst p q; rfl

lemma endpoint {n : SimplexCategory} (z : (R a b).obj (op n)) :
    comp (action (left n ⦋0⦌)) (dataOf z) = constant a n ∧
    comp (action (right n ⦋0⦌)) (dataOf z) = constant b ⦋0⦌ := by
  obtain ⟨h,l⟩ := z.property
  constructor
  · change (CoherentNerve A).map (left n ⦋0⦌).op (SSet.yonedaEquiv z.val) = _
    erw [SSet.yonedaEquiv_naturality,h]
    rfl
  · change (CoherentNerve A).map (right n ⦋0⦌).op (SSet.yonedaEquiv z.val) = _
    erw [SSet.yonedaEquiv_naturality,l]
    rfl

lemma botEq (z : (R a b).obj (op n)) (i : V n) : (dataOf z).obj (L n i) = a :=
  congrArg (fun F => F.obj i) (endpoint z).1
lemma topEq (z : (R a b).obj (op n)) : (dataOf z).obj (T n) = b :=
  congrArg (fun F => F.obj 0) (endpoint z).2

lemma inside (i j : V n) (w : Simp.{u} (L n i) (L n j) d) :
    ∃ x : Simp.{u} i j d, ((action (left n ⦋0⦌)).map i j).app (op d) x = w := by
  let x : Simp.{u} i j d := {
    obj k := ⟨⟨L n ⁻¹' (w.obj k).down.val,(w.obj k).down.property.1,
      (w.obj k).down.property.2.1,fun _ h => (w.obj k).down.property.2.2 h⟩⟩
    map f := by
      have h := leOfHom (w.map f)
      exact homOfLE (by intro p hp; exact h hp) }
  refine ⟨x,?_⟩
  apply chainEq; intro k
  apply Set.image_preimage_eq_of_subset (f := L n)
  intro p hp
  rcases splitV p with ⟨r,rfl⟩|rfl
  · exact ⟨r,rfl⟩
  exact ((ltT j).not_ge ((w.obj k).down.property.2.2 hp).2).elim

lemma botUnit (z : (R a b).obj (op n)) (i j : V n) (w : Simp.{u} (L n i) (L n j) d) :
    (ev (dataOf z) (botEq z i) (botEq z j)).app (op d) w = unit a (op d) := by
  obtain ⟨x,rfl⟩ := inside i j w
  rw [← ev_pre]
  generalize_proofs hi hj
  revert hi hj
  rw [(endpoint z).1]
  intro hi hj
  rfl

def crossMap (z : (R a b).obj (op n)) (i : V n) : Cross i ⟶ S.Hom a b :=
  ev (dataOf z) (botEq z i) (topEq z)

lemma cutMap (z : (R a b).obj (op n)) (i j : V n) (x : Simp.{u} (L n i) (L n j) d)
    (y : Simp.{u} (L n j) (T n) d) :
    (crossMap z i).app (op d) ((mul _ _ _).app (op d) (y,x)) =
      (crossMap z j).app (op d) y := by
  unfold crossMap
  rw [ev_comp _ _ (botEq z j),botUnit,unit_comp]

abbrev Tail (i : V n) (d : SimplexCategory) := Simp.{u} (L n i) (T n) d

lemma stripSurj (z : Cell.{u} n d) : ∃ (i : V n) (w : Tail.{u} i d), mk (strip i w) = z := by
  obtain ⟨x,rfl⟩ := surj z
  let i := peak x 0
  let w : Tail.{u} i d := {
    obj k := ⟨⟨insert (T n) (L n '' (normal x).sets k),
      Or.inr ⟨i,first (normal x) k ⟨(greatest x 0).1,by simp [i]⟩,rfl⟩,Or.inl rfl,by
        rintro _ (rfl|⟨p,hp,rfl⟩)
        · exact ⟨(ltT i).le,le_rfl⟩
        exact ⟨hp.2,(ltT p).le⟩⟩⟩
    map f := homOfLE (Set.insert_subset_insert (Set.image_mono ((normal x).mono (leOfHom f)))) }
  have e : strip i w = normal x := by
    apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext k; ext p
    change (L n p = T n ∨ L n p ∈ L n '' (normal x).sets k) ↔ _
    rw [or_iff_right (ltT p).ne]
    exact ⟨fun ⟨q,hq,he⟩ => lower_inj he ▸ hq,fun hp => ⟨_,hp,rfl⟩⟩
  exact ⟨i,w,by rw [e,← reduce]⟩

lemma relOfEq {x y : Flag n d} (h : mk.{u} x = mk y) : Rel x y := by
  have E := (Canonical x y).mp h
  have H : ∀ k p, (p ∈ x.sets k ∧ peak x 0 ≤ p) ↔ (p ∈ y.sets k ∧ peak y 0 ≤ p) :=
    fun k p => Set.ext_iff.mp (congrArg (fun w => w.sets k) E) p
  have e := (H 0 _).mp ⟨(greatest x 0).1,le_rfl⟩
  exact ⟨_,(greatest x 0).1,e.1,fun k p l =>
    ⟨fun hp => ((H k p).mp ⟨hp,l⟩).1,fun hp => ((H k p).mpr ⟨hp,e.2.trans l⟩).1⟩⟩

lemma trim (z : (R a b).obj (op n)) (i : V n) (w : Tail.{u} i d)
    (r : V n) (hr : r ∈ (strip i w).sets 0) :
    ∃ t : Tail.{u} r d, (crossMap z r).app (op d) t = (crossMap z i).app (op d) w ∧
      ∀ k p, p ∈ (strip r t).sets k ↔ p ∈ (strip i w).sets k ∧ r ≤ p := by
  obtain ⟨x,t,ht,H⟩ := splitChain w (L n r) hr
  refine ⟨t,?_,?_⟩
  · rw [← ht,cutMap]
  intro k p
  constructor
  · intro hp
    have l := ((t.obj k).down.property.2.2 hp).1
    exact ⟨(H k _ l).mp hp,l⟩
  · exact fun hp => (H k (L n p) hp.2).mpr hp.1

lemma sameValue (z : (R a b).obj (op n)) (i j : V n) (w : Tail.{u} i d) (v : Tail.{u} j d)
    (h : mk.{u} (strip i w) = mk (strip j v)) :
    (crossMap z i).app (op d) w = (crossMap z j).app (op d) v := by
  obtain ⟨r,hr,hs,H⟩ := relOfEq h
  obtain ⟨x,hx,ex⟩ := trim z i w r hr
  obtain ⟨y,hy,ey⟩ := trim z j v r hs
  rw [← hx,← hy]
  apply congrArg
  apply chainEq; intro k; ext p
  rcases splitV p with ⟨q,rfl⟩|rfl
  · exact (ex k q).trans ((and_congr_left fun l => H k q l).trans (ey k q).symm)
  exact iff_of_true (x.obj k).down.property.2.1 (y.obj k).down.property.2.1

def valQ (z : (R a b).obj (op n)) (x : Cell.{u} n d) : (S.Hom a b).obj (op d) :=
  (crossMap z (stripSurj x).choose).app _ (stripSurj x).choose_spec.choose

lemma valStrip (z : (R a b).obj (op n)) (i : V n) (w : Tail.{u} i d) :
    valQ z (mk (strip i w)) = (crossMap z i).app (op d) w :=
  sameValue z _ _ _ _ (stripSurj _).choose_spec.choose_spec

def toQ (z : (R a b).obj (op n)) : Q.obj n ⟶ S.Hom a b where
  app _ := ↾fun x => valQ z x
  naturality d e f := by
    apply ConcreteCategory.hom_ext; intro x
    obtain ⟨i,w,rfl⟩ := stripSurj x
    change valQ z (mk (strip i ((Cross i).map f w))) =
      (S.Hom a b).map f (valQ z (mk (strip i w)))
    rw [valStrip,valStrip]
    exact (crossMap z i).naturality_apply f w

lemma matches_iff (z : (R a b).obj (op n)) (g : Q.obj n ⟶ S.Hom a b) :
    toQ z = g ↔ Matches z g := by
  constructor
  · rintro rfl i d w
    exact (ev_heq _ (botEq z i) (topEq z) w).trans (heq_of_eq (valStrip z i w).symm)
  · intro h
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨i,w,rfl⟩ := stripSurj x
    exact (valStrip z i w).trans (eq_of_heq
      ((ev_heq _ (botEq z i) (topEq z) w).symm.trans (h i _ w)))

lemma lastUnit (F : SimplicialFunctor (V n) A) (i : V n) (w : Simp.{u} i i d) :
    (F.map i i).app (op d) w = unit (F.obj i) (op d) := by
  have e : w = (one i).app (op d) PUnit.unit := by
    apply chainEq; intro k
    exact Set.Subset.antisymm (fun p hp => by
      obtain ⟨l,h⟩ := (w.obj k).down.property.2.2 hp
      exact show p = i from le_antisymm h l)
      (Set.singleton_subset_iff.mpr (w.obj k).down.property.1)
  rw [e]
  exact congrArg (fun f : 𝟙_ SSet ⟶ S.Hom (F.obj i) (F.obj i) =>
    f.app (op d) PUnit.unit) (F.map_id i)

lemma mapExt {F G : SimplicialFunctor (V n) A} (ho : ∀ i, F.obj i = G.obj i)
    (h : ∀ i j d (w : Simp.{u} i j d),
      HEq ((F.map i j).app (op d) w) ((G.map i j).app (op d) w)) : F = G := by
  cases F with | mk p f fi fc =>
   cases G with | mk q g gi gc =>
    change ∀ i, p i = q i at ho
    cases funext ho
    suffices f = g by subst g; rfl
    funext i j
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro w
    exact eq_of_heq (h i j d.unop w)

lemma injQ : Function.Injective (toQ (a := a) (b := b) (n := n)) := by
  intro z w h
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  change dataOf z = dataOf w
  have ho : ∀ i, (dataOf z).obj i = (dataOf w).obj i := by
    intro i
    rcases splitV i with ⟨j,rfl⟩|rfl
    · exact (botEq z j).trans (botEq w j).symm
    exact (topEq z).trans (topEq w).symm
  apply mapExt ho
  intro i j d x
  rcases splitV i with ⟨i,rfl⟩|rfl <;> rcases splitV j with ⟨j,rfl⟩|rfl
  · exact (ev_heq _ (botEq z i) (botEq z j) x).trans
      ((heq_of_eq ((botUnit z i j x).trans (botUnit w i j x).symm)).trans
        (ev_heq _ (botEq w i) (botEq w j) x).symm)
  · exact ((matches_iff z _).mp h i d x).trans ((matches_iff w _).mp rfl i d x).symm
  · exact ((ltT j).not_ge (ordered x)).elim
  · rw [lastUnit,lastUnit,ho]

def restriction (i : V n) : Cross.{u} i ⟶ Q.obj n where
  app _ := ↾fun w => mk (strip i w)
  naturality _ _ _ := rfl

lemma joinStrip (i j : V n) (x : Simp.{u} (L n i) (L n j) d) (y : Tail.{u} j d) :
    mk.{u} (strip i ((mul _ _ _).app (op d) (y,x))) = mk (strip j y) := by
  apply congrArg ULift.up
  apply Quot.sound
  refine ⟨j,Or.inr (y.obj 0).down.property.1,(y.obj 0).down.property.1,?_⟩
  intro k p l
  refine ⟨?_,Or.inr⟩
  rintro (h|h)
  · have e : p = j := le_antisymm ((x.obj k).down.property.2.2 h).2 l
    subst p
    exact (y.obj k).down.property.1
  exact h

def label (a b : A) (i : W n) := if i = T n then b else a
omit S in
lemma lo (a b : A) (i : V n) : label a b (L n i) = a := ite_eq_right (ltT i).ne
omit S in
lemma hi (a b : A) (n : SimplexCategory) : label a b (T n) = b := ite_eq_left rfl

def retype {p q r s : A} {X : SSet.{u}} (hp : p = r) (hq : q = s)
    (f : X ⟶ S.Hom p q) : X ⟶ S.Hom r s := by subst r s; exact f

lemma retype_app {p q r s : A} {X : SSet.{u}} (hp : p = r) (hq : q = s)
    (f : X ⟶ S.Hom p q) (x : X.obj (op d)) :
    HEq (f.app (op d) x) ((retype hp hq f).app (op d) x) := by subst r s; rfl

def trivialMap (a : A) (X : SSet.{u}) : X ⟶ S.Hom a a where
  app d := ↾fun _ => unit a d
  naturality i j f := by
    apply ConcreteCategory.hom_ext; intro z
    exact (S.id a).naturality_apply f PUnit.unit

def changeEnds {i j k r : V n} (h : i = k) (l : j = r) (w : Simp.{u} i j d) : Simp.{u} k r d := by subst k r; exact w
variable (g : Q.obj n ⟶ S.Hom a b)
include g in
lemma rawExists (p q : W n) :
    ∃ f : hom p q ⟶ S.Hom (label a b p) (label a b q),
      ∀ d (w : Simp.{u} p q d),
      (q ≠ T n → HEq (f.app (op d) w) (unit a (op d))) ∧
      (p = T n → HEq (f.app (op d) w) (unit b (op d))) ∧
      (∀ (i : V n) (h : p = L n i) (l : q = T n),
        HEq (f.app (op d) w) (g.app (op d) (mk (strip i (changeEnds h l w))))) := by
  rcases splitV p with ⟨i,rfl⟩|rfl <;> rcases splitV q with ⟨j,rfl⟩|rfl
  · refine ⟨retype (lo a b i).symm (lo a b j).symm (trivialMap a _),fun d w =>
      ⟨fun _ => (retype_app _ _ _ w).symm,fun e => ((ltT i).ne e).elim,
        fun _ _ e => ((ltT j).ne e).elim⟩⟩
  · refine ⟨retype (lo a b i).symm (hi a b n).symm (restriction i ≫ g),fun d w =>
      ⟨fun h => (h rfl).elim,fun e => ((ltT i).ne e).elim,?_⟩⟩
    intro j h l
    have e := lower_inj h
    subst j
    exact (retype_app _ _ (restriction i ≫ g) w).symm
  · refine ⟨{ app d := ↾fun x => ((ltT j).not_ge (ordered x)).elim
              naturality := by
                intro d e f; apply ConcreteCategory.hom_ext; intro w
                exact ((ltT j).not_ge (ordered w)).elim },?_⟩
    exact fun _ w => ((ltT j).not_ge (ordered w)).elim
  · refine ⟨retype (hi a b n).symm (hi a b n).symm (trivialMap b _),fun d w =>
      ⟨fun h => (h rfl).elim,fun _ => (retype_app _ _ _ w).symm,
        fun i h _ => ((ltT i).ne h.symm).elim⟩⟩

def raw (p q : W n) := (rawExists g p q).choose

lemma rawLow (i j : V n) (w : Simp.{u} (L n i) (L n j) d) :
    HEq ((raw g _ _).app (op d) w) (unit a (op d)) :=
  ((rawExists g _ _).choose_spec d w).1 (ltT j).ne

lemma rawTop (w : Simp.{u} (T n) (T n) d) :
    HEq ((raw g _ _).app (op d) w) (unit b (op d)) :=
  ((rawExists g _ _).choose_spec d w).2.1 rfl

lemma rawCross (i : V n) (w : Tail.{u} i d) :
    HEq ((raw g _ _).app (op d) w) (g.app (op d) (mk (strip i w))) :=
  ((rawExists g _ _).choose_spec d w).2.2 i rfl rfl

lemma byComp {p q r p' q' r' : A} (hp : p = p') (hq : q = q') (hr : r = r')
    {x : (S.Hom p q).obj (op d)} {y : (S.Hom q r).obj (op d)} {z : (S.Hom p r).obj (op d)}
    {x' : (S.Hom p' q').obj (op d)} {y' : (S.Hom q' r').obj (op d)}
    {z' : (S.Hom p' r').obj (op d)}
    (hx : HEq x x') (hy : HEq y y') (hz : HEq z z')
    (h : z' = (S.comp p' q' r').app (op d) (y',x')) :
    z = (S.comp p q r).app (op d) (y,x) := by
  subst p' q' r'
  rw [eq_of_heq hx,eq_of_heq hy,eq_of_heq hz,h]

lemma compUnit (a b : A) (d : SimplexCategoryᵒᵖ) (z : (S.Hom a b).obj d) :
    (S.comp a b b).app d (unit b d,z) = z :=
  ConcreteCategory.congr_hom (congrArg (fun f => NatTrans.app f d) (S.left_unit a b)) z

lemma rawComp (p q r : W n) (x : Simp.{u} p q d) (y : Simp.{u} q r d) :
    (raw g p r).app (op d) ((mul p q r).app (op d) (y,x)) =
    (S.comp _ _ _).app (op d) ((raw g q r).app (op d) y,(raw g p q).app (op d) x) := by
  rcases splitV p with ⟨i,rfl⟩|rfl <;> rcases splitV q with ⟨j,rfl⟩|rfl <;>
    rcases splitV r with ⟨k,rfl⟩|rfl
  · exact byComp (lo a b i) (lo a b j) (lo a b k) (rawLow g i j x) (rawLow g j k y)
      (rawLow g i k _) (unit_comp _ _ _ _).symm
  · refine byComp (lo a b i) (lo a b j) (hi a b n) (rawLow g i j x) (rawCross g j y)
      (rawCross g i _) ?_
    rw [joinStrip,unit_comp]
  · exact ((ltT k).not_ge (ordered y)).elim
  · refine byComp (lo a b i) (hi a b n) (hi a b n) (rawCross g i x) (rawTop g y)
      (rawCross g i _) ?_
    have he : (mul _ _ _).app (op d) (y,x) = x := by
      apply chainEq; intro t
      apply Set.union_eq_self_of_subset_right
      intro p hp
      have e := (y.obj t).down.property.2.2 hp
      rw [le_antisymm e.2 e.1]
      exact (x.obj t).down.property.2.1
    rw [he,compUnit]
  · exact ((ltT j).not_ge (ordered x)).elim
  · exact ((ltT j).not_ge (ordered x)).elim
  · exact ((ltT k).not_ge (ordered y)).elim
  · exact byComp (hi a b n) (hi a b n) (hi a b n) (rawTop g x) (rawTop g y)
      (rawTop g _) (unit_comp _ _ _ _).symm

lemma unit_heq {p q : A} (h : p = q) : HEq (unit p (op d)) (unit q (op d)) := by subst q; rfl

def assemble : SimplicialFunctor (W n) A where
  obj := label a b
  map := raw g
  map_id p := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change (raw g p p).app d ((one p).app d x) = unit (label a b p) d
    rcases splitV p with ⟨i,rfl⟩|rfl
    · exact eq_of_heq ((rawLow g i i _).trans (unit_heq (lo a b i)).symm)
    exact eq_of_heq ((rawTop g _).trans (unit_heq (hi a b n)).symm)
  map_comp p q r := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨y,x⟩
    exact rawComp g p q r x y

lemma assemble_left : comp (action (left n ⦋0⦌)) (assemble g) = constant a n := by
  apply mapExt (fun i => lo a b i)
  intro i j d x
  exact rawLow g i j (((action (left n ⦋0⦌)).map i j).app (op d) x)

lemma assemble_right : comp (action (right n ⦋0⦌)) (assemble g) = constant b ⦋0⦌ := by
  apply mapExt
  · intro i
    have h : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst i
    exact hi a b n
  intro i j d x
  have h : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  have l : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst i j
  exact rawTop g (((action (right n ⦋0⦌)).map 0 0).app (op d) x)

def pack (F : SimplicialFunctor (W n) A)
    (hl : comp (action (left n ⦋0⦌)) F = constant a n)
    (hr : comp (action (right n ⦋0⦌)) F = constant b ⦋0⦌) : (R a b).obj (op n) := by
  refine ⟨SSet.yonedaEquiv.symm F,?_,?_⟩
  · apply SSet.yonedaEquiv.injective
    erw [← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply]
    exact hl
  · apply SSet.yonedaEquiv.injective
    erw [← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply]
    exact hr

lemma dataPack (F : SimplicialFunctor (W n) A) (hl hr) :
    dataOf (pack (a := a) (b := b) F hl hr) = F :=
  (SSet.yonedaEquiv (X := CoherentNerve A) (n := cat n ⦋0⦌)).apply_symm_apply F

lemma ontoQ : Function.Surjective (toQ (a := a) (b := b) (n := n)) := by
  intro g
  refine ⟨pack (assemble g) (assemble_left g) (assemble_right g),(matches_iff _ _).mpr ?_⟩
  intro i d w
  erw [dataPack]
  exact rawCross g i w

abbrev extMap (f : m ⟶ n) := (block f (𝟙 ⦋0⦌)).toOrderHom

lemma extLow (f : m ⟶ n) (i : V m) : extMap f (L m i) = L n (f.toOrderHom i) :=
  congrArg (fun h => SimplexCategory.Hom.toOrderHom h i) (left_block f (𝟙 ⦋0⦌))

lemma extHigh (f : m ⟶ n) : extMap f (T m) = T n :=
  congrArg (fun h => SimplexCategory.Hom.toOrderHom h 0) (right_block f (𝟙 ⦋0⦌))

lemma endsSets {i j k r : V n} (h : i = k) (l : j = r) (w : Simp.{u} i j d) (t : V d) :
    ((changeEnds h l w).obj t).down.val = (w.obj t).down.val := by subst k r; rfl

lemma endsMap (F : SimplicialFunctor (V n) A) {i j k r : V n} (h : i = k) (l : j = r)
    (w : Simp.{u} i j d) :
    HEq ((F.map i j).app (op d) w) ((F.map k r).app (op d) (changeEnds h l w)) := by
  subst k r; rfl

def pushTail (f : m ⟶ n) (i : V m) (w : Tail.{u} i d) : Tail.{u} (f.toOrderHom i) d :=
  changeEnds (extLow f i) (extHigh f)
    (((action (block f (𝟙 ⦋0⦌))).map (L m i) (T m)).app (op d) w)

lemma stripPush (f : m ⟶ n) (i : V m) (w : Tail.{u} i d) :
    strip _ (pushTail f i w) = push (strip i w) f := by
  apply Specs.JointFoundations.FND08.PQ.Flag.ext; funext t; ext p
  change L n p ∈ ((pushTail f i w).obj t).down.val ↔ _
  unfold pushTail
  erw [endsSets]
  change L n p ∈ extMap f '' (w.obj t).down.val ↔ p ∈ f.toOrderHom '' (strip i w).sets t
  constructor
  · rintro ⟨j,hj,h⟩
    rcases splitV j with ⟨k,rfl⟩|rfl
    · rw [extLow] at h
      exact ⟨k,hj,lower_inj h⟩
    rw [extHigh] at h
    exact ((ltT p).ne h.symm).elim
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,hj,extLow f j⟩

lemma dataPull (f : m ⟶ n) (z : (R a b).obj (op n)) :
    dataOf ((R a b).map f.op z) = comp (action (block f (𝟙 ⦋0⦌))) (dataOf z) :=
  (SSet.yonedaEquiv_naturality (block f (𝟙 ⦋0⦌)) z.val).symm

theorem Identification : Specs.JointFoundations.FND08.PQ.Identification.{u,v} := by
  intro A S a b
  refine ⟨fun n => Equiv.ofBijective toQ ⟨injQ,ontoQ⟩,fun _ => matches_iff,?_⟩
  intro m n f z
  change toQ _ = Q.map f ≫ toQ z
  apply (matches_iff _ _).mpr
  intro i d w
  erw [dataPull]
  have h := (matches_iff z _).mp rfl _ d (pushTail f i w)
  rw [stripPush] at h
  exact (endsMap (dataOf z) (extLow f i) (extHigh f)
    (((action (block f (𝟙 ⦋0⦌))).map (L m i) (T m)).app (op d) w)).trans h

variable {B : Type v} [U : SimplicialCategory.{u} B]

lemma constant_post (F : SimplicialFunctor A B) (a : A) (n : SimplexCategory) :
    comp (constant a n) F = constant (F.obj a) n := by
  apply mapExt
  · intro i; rfl
  intro i j d w
  exact heq_of_eq (congrArg (fun h : 𝟙_ SSet ⟶ U.Hom (F.obj a) (F.obj a) =>
    h.app (op d) PUnit.unit) (F.map_id a))

lemma post_heq (F : SimplicialFunctor A B) {p q : A} (hp : p = a) (hq : q = b)
    {x : (S.Hom p q).obj (op d)} {y : (S.Hom a b).obj (op d)} (h : HEq x y) :
    HEq ((F.map p q).app (op d) x) ((F.map a b).app (op d) y) := by
  subst p q
  rw [eq_of_heq h]

theorem Functorial : Specs.JointFoundations.FND08.PQ.Functorial.{u,v} := by
  intro A B S U F a b n z g hg
  have l : comp (action (left n ⦋0⦌)) (comp (dataOf z) F) = constant (F.obj a) n := by
    rw [← HC.assoc,(endpoint z).1,constant_post]
  have r : comp (action (right n ⦋0⦌)) (comp (dataOf z) F) = constant (F.obj b) ⦋0⦌ := by
    rw [← HC.assoc,(endpoint z).2,constant_post]
  refine ⟨pack _ l r,?_,?_⟩
  · apply SSet.yonedaEquiv.injective
    exact dataPack _ l r
  intro i d w
  erw [dataPack]
  exact post_heq F (botEq z i) (topEq z) (hg i d w)

end JointFoundations.FND08.PQ
