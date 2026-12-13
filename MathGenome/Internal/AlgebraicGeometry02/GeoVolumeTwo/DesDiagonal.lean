import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES02
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesDiagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj GrpObj
open GeoVolumeTwo.Stacks GeoVolumeTwo.Stacks.Object
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.DesDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]
  {A B U V W R C : Over S} {x : Object G X A} {y : Object G X B}

lemma extIso {a b : BundleIso x y V} (l : a.l = b.l) (r : a.r = b.r)
    (h : ∀ {U} (k : U ⟶ V) p e e', a.app k p e = b.app k p e') : a = b := by
  cases a; cases b; cases l; cases r
  congr 1; funext U k p e; exact h k p e e

lemma pre_comp (a : BundleIso x y V) (f : U ⟶ V) (g : W ⟶ U) :
    (a.pre f).pre g = a.pre (g ≫ f) := by
  apply extIso (Category.assoc ..).symm (Category.assoc ..).symm
  intro Z k p e e'
  dsimp [BundleIso.pre]; congr 1

lemma pre_id (a : BundleIso x y V) : a.pre (𝟙 _) = a := by
  apply extIso (Category.id_comp _) (Category.id_comp _)
  intro Z k p e e'
  dsimp [BundleIso.pre]; congr 1

lemma forget_pre (d : DiagPoint x y V) (f : U ⟶ V) :
    forgetPoint (d.pre f) = (forgetPoint d).pre f := by
  have h : HEq (d.pre f).iso (d.iso.pre f) := d.pre_iso f
  have aux {x₁ x₂ y₁ y₂ : Object G X U} {a : Arrow x₁ y₁} {b : Arrow x₂ y₂}
      (ex : x₁ = x₂) (ey : y₁ = y₂) (ha : HEq a b)
      {Z} (k : Z ⟶ U) p q e e' (hp : HEq p q) :
      HEq (a.hom.app k p e) (b.hom.app k q e') := by
    subst x₂ y₂; cases ha; cases hp; rfl
  apply extIso rfl rfl
  intro Z k p e e'
  exact eq_of_heq (aux (pullComp f d.l x).symm (pullComp f d.r y).symm h k p p e
    (by change _ = k ≫ (f ≫ d.l) ≫ x.along at e'; simpa using e') HEq.rfl)

lemma forget_injective : Function.Injective (forgetPoint (x := x) (y := y) (V := V)) := by
  rintro ⟨i,j,a⟩ ⟨i',j',b⟩ e
  have l : i = i' := congrArg BundleIso.l e
  have r : j = j' := congrArg BundleIso.r e
  subst i' j'
  change Arrow (pull i x) (pull j y) at a b
  have h : a.hom = b.hom := by
    unfold forgetPoint at e
    injection e with _ _ he
    exact Map.ext (fun k p ep => by
      exact congrFun (congrFun (congrFun (congrFun he _) k) p) ep)
  have hi : a.inv = b.inv := by
    calc
      _ = (a.inv.thenMap b.hom).thenMap b.inv := by
        change a.inv = a.inv.thenMap (b.hom.thenMap b.inv)
        rw [b.left]; rfl
      _ = _ := by rw [← h, a.right]; rfl
  cases Arrow.ext h hi
  rfl

lemma liftPoint (a : BundleIso x y V) (ha : a.Preserves) :
    ∃ d : DiagPoint x y V, forgetPoint d = a := by
  let f : Map (pull a.l x) (pull a.r y) :=
    ⟨a.app, a.over, a.natural, a.action, ha⟩
  let g := fun {Z : Over S} (k : Z ⟶ V) q e => (a.bij k q e).choose
  have hg {Z : Over S} (k : Z ⟶ V) q e : ∃ ep, a.app k (g k q e) ep = q :=
    (a.bij k q e).choose_spec.1
  have uniq {Z : Over S} (k : Z ⟶ V) q e p ep (h : a.app k p ep = q) :
      p = g k q e := (a.bij k q e).choose_spec.2 p ⟨ep,h⟩
  let b : Map (pull a.r y) (pull a.l x) := {
    app := g
    over := fun k q e => (hg k q e).choose
    natural := by
      intro Z D m k q e
      obtain ⟨ep,hp⟩ := hg k q e
      refine uniq _ _ (by rw [Category.assoc,e,Category.assoc]) _ (by simp [ep]) ?_
      exact (a.natural m k _ ep).symm.trans (by rw [hp])
    action := by
      intro Z k q e t
      obtain ⟨ep,hp⟩ := hg k q e
      symm
      refine uniq _ _ ((y.data.over _ _).trans e) _ ((x.data.over _ _).trans ep) ?_
      exact (a.action k _ ep t).trans (by rw [hp])
    preserve := by
      intro Z k q e
      obtain ⟨ep,hp⟩ := hg k q e
      exact (ha k _ ep).symm.trans (by rw [hp]) }
  have l : f.thenMap b = .refl _ := Map.ext fun k p e => (uniq k _ (a.over k p e) p e rfl).symm
  have r : b.thenMap f = .refl _ := Map.ext fun k q e => (hg k q e).choose_spec
  exact ⟨⟨a.l,a.r,⟨f,b,l,r⟩⟩, rfl⟩

lemma closed_rep (a : BundleIso x y R) (ha : ∀ V : Over S,
    Function.Bijective (fun f : V ⟶ R => a.pre f)) (i : C ⟶ R) [Mono i]
    (hi : ∀ (V : Over S) (f : V ⟶ R), (a.pre f).Preserves ↔ ∃ k : V ⟶ C, k ≫ i = f) :
    ∃ d : DiagPoint x y C, forgetPoint d = a.pre i ∧
      ∀ V : Over S, Function.Bijective (fun f : V ⟶ C => d.pre f) := by
  obtain ⟨d,hd⟩ := liftPoint _ ((hi C i).mpr ⟨𝟙 _,Category.id_comp i⟩)
  refine ⟨d,hd,fun V => ⟨?_,?_⟩⟩
  · intro f g e
    apply (cancel_mono i).mp
    apply (ha V).1
    have t := congrArg forgetPoint e
    simpa only [forget_pre,hd,pre_comp] using t
  · intro b
    obtain ⟨f,hf⟩ := (ha V).2 (forgetPoint b)
    change a.pre f = _ at hf
    obtain ⟨k,rfl⟩ := (hi V f).mp (by rw [hf]; exact b.iso.hom.preserve)
    refine ⟨k,forget_injective ?_⟩
    rw [forget_pre,hd,pre_comp,hf]


lemma preserves_pre {a : BundleIso x y V} (h : a.Preserves) (f : U ⟶ V) :
    (a.pre f).Preserves := fun k p e => h (k ≫ f) p (by simpa [BundleIso.pre] using e)

/-- After choosing a frame for the source, equivariance reduces compatibility to a single equality. -/
lemma local_closed [IsSeparated X.hom] (a : BundleIso x y V)
    (hx : x.data.TrivialOn (a.l ≫ x.along)) :
    ∃ (D : Over S) (i : D ⟶ V), IsClosedImmersion i.left ∧
      ∀ (U : Over S) (f : U ⟶ V), (a.pre f).Preserves ↔ ∃ k : U ⟶ D, k ≫ i = f := by
  obtain ⟨s,hs,ht⟩ := hx
  let q := a.app (𝟙 V) s (hs.trans (Category.id_comp _).symm)
  let b := q ≫ y.data.uMap
  let c := s ≫ x.data.uMap
  refine ⟨_,equalizer.ι b c,inferInstance,fun U f => ?_⟩
  have eq {Z : Over S} (g : Z ⟶ V) (e) : a.app g (g ≫ s) e = g ≫ q := by
    unfold q
    rw [a.natural]; congr 1
  constructor
  · intro h
    have t := h (𝟙 U) (f ≫ s) (by simp [BundleIso.pre,hs])
    have w : f ≫ b = f ≫ c := by
      dsimp [BundleIso.pre] at t
      unfold b c
      rw [← Category.assoc, ← Category.assoc f s, ← eq f (by simp [hs])]
      convert t using 2
      congr 1
    exact ⟨equalizer.lift f w, equalizer.lift_ι ..⟩
  · rintro ⟨m,hm⟩ Z k p e
    have hf : f ≫ b = f ≫ c := by rw [← hm,Category.assoc,equalizer.condition,Category.assoc]
    obtain ⟨g,hg,_⟩ := ht Z (k ≫ f) p (by simpa [BundleIso.pre] using e)
    subst p
    dsimp [BundleIso.pre]
    rw [a.action _ _ (by simp [hs]), y.data.equiv, x.data.equiv, eq]
    congr 1
    simpa [b,c] using congrArg (fun z => k ≫ z) hf

variable {J : Type (u+1)} {T : Over S} {D : J → Over S}
abbrev Covers (f : ∀ i, D i ⟶ T) :=
  Presieve.ofArrows (fun i => (D i).left) (fun i => (f i).left) ∈ Scheme.fpqcPrecoverage T.left
variable {f : ∀ i, D i ⟶ T}

lemma pull_cover (hf : Covers f) (k : V ⟶ T) :
    Covers (fun i => pullback.fst k (f i)) := by
  exact Precoverage.mem_coverings_of_isPullback (fun i => (f i).left) hf k.left
    (fun i => (pullback.fst k (f i)).left) (fun i => (pullback.snd k (f i)).left)
    (fun i => (IsPullback.of_hasPullback k (f i)).map (Over.forget S))

lemma glue (hf : Covers f) (b : ∀ i, D i ⟶ V)
    (h : ∀ i j (Z : Over S) (m : Z ⟶ D i) (n : Z ⟶ D j),
      m ≫ f i = n ≫ f j → m ≫ b i = n ≫ b j) :
    ∃! a : T ⟶ V, ∀ i, f i ≫ a = b i := by
  have ht : Sieve.ofArrows D f ∈ Scheme.fpqcTopology.over S T := by
    rw [GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
    exact Precoverage.generate_mem_toGrothendieck hf
  have hs : (Presieve.ofArrows D f).IsSheafFor (yoneda.obj V) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fpqcTopology.over S) (yoneda.obj V)).isSheafFor _ ht
  exact (Presieve.isSheafFor_arrows_iff _ _).mp hs b h

lemma sep (hf : Covers f) {a b : T ⟶ V} (e : ∀ i, f i ≫ a = f i ≫ b) : a = b :=
  (glue hf (fun i => f i ≫ b) (by intros; simp [← Category.assoc, *])).unique e (fun _ => rfl)

lemma sepOver (hf : Covers f) (k : V ⟶ T) {a b : V ⟶ W}
    (e : ∀ i (Z : Over S) (m : Z ⟶ V) (n : Z ⟶ D i), m ≫ k = n ≫ f i →
      m ≫ a = m ≫ b) : a = b :=
  sep (pull_cover hf k) (fun i => e i _ _ _ pullback.condition)

/-- Glue values specified for all lifts to the cover, using the pullbacks along k. -/
lemma glueOver (hf : Covers f) (k : V ⟶ T)
    (b : ∀ i (Z : Over S) (m : Z ⟶ V) (n : Z ⟶ D i), m ≫ k = n ≫ f i → (Z ⟶ W))
    (nat : ∀ i j Z m n e U (l : U ⟶ Z) n' e',
      l ≫ b i Z m n e = b j U (l ≫ m) n' e') :
    ∃ a : V ⟶ W, ∀ i Z m n e, m ≫ a = b i Z m n e := by
  let c i := b i _ (pullback.fst k (f i)) (pullback.snd k (f i)) pullback.condition
  obtain ⟨a,ha,_⟩ := glue (pull_cover hf k) c (by
    intro i j Z m n h
    unfold c
    rw [nat i j _ _ _ _ Z m (n ≫ pullback.snd k (f j)) (by rw [h,Category.assoc,pullback.condition,Category.assoc]),
      nat j j _ _ _ _ Z n (n ≫ pullback.snd k (f j)) (by rw [Category.assoc,pullback.condition,Category.assoc])]
    congr 1)
  refine ⟨a,?_⟩
  intro i Z m n e
  let l := pullback.lift m n e
  have hl : l ≫ pullback.fst k (f i) = m := pullback.lift_fst ..
  have w := nat i i _ _ _ pullback.condition Z l n (by rw [hl,e])
  calc
    _ = l ≫ c i := by rw [← ha,← Category.assoc,hl]
    _ = _ := w.trans (by congr 1)

lemma triv_pre {H : Bundle G} {t : V ⟶ H.T} (h : H.TrivialOn t) (k : U ⟶ V) :
    H.TrivialOn (k ≫ t) := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨k ≫ s,by simp [hs],fun Z g p e => by
    rw [← Category.assoc]; exact ht Z _ p (by simp [e])⟩

lemma triv_cover (x : Object G X A) (l : T ⟶ A) :
    Sieve.generate (fun _ f => x.data.TrivialOn (f ≫ l ≫ x.along)) ∈
      Scheme.fppfTopology.over S T := by
  apply (Scheme.fppfTopology.over S).superset_covering _
    ((Scheme.fppfTopology.over S).pullback_stable (l ≫ x.along) x.data.principal)
  rintro Z f ⟨W,m,n,h,e⟩
  exact Sieve.le_generate _ _ _ (e ▸ triv_pre h m)

lemma common (x : Object G X A) (y : Object G X B) (l : T ⟶ A) (r : T ⟶ B) :
    ∃ (J : Type (u+1)) (D : J → Over S) (f : ∀ i, D i ⟶ T), Covers f ∧
      ∀ i, x.data.TrivialOn (f i ≫ l ≫ x.along) ∧ y.data.TrivialOn (f i ≫ r ≫ y.along) := by
  have h := (Scheme.fppfTopology.over S).intersection_covering (triv_cover x l) (triv_cover y r)
  rw [GrothendieckTopology.mem_over_iff] at h
  let : Scheme.fppfPrecoverage.HasIsos := ⟨fun a _ => a.singleton_mem_fppfPrecoverage⟩
  obtain ⟨P,hP,hsub⟩ := Scheme.fppfPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp h
  obtain ⟨I,E,p,rfl⟩ := P.exists_eq_ofArrows
  refine ⟨I,fun i => Over.mk (p i ≫ T.hom),fun i => Over.homMk (p i),
    Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hP,?_⟩
  intro i
  have hm := (Sieve.overEquiv_iff _ (p i)).mp (hsub _ _ (.mk i))
  obtain ⟨⟨_,a,b,hb,e⟩,⟨_,c,d,hd,e'⟩⟩ := hm
  constructor
  · dsimp only; rw [← e,Category.assoc]; exact triv_pre hb a
  · dsimp only; rw [← e',Category.assoc]; exact triv_pre hd c

structure Frame (H : Bundle G) (t : V ⟶ H.T) where
  s : V ⟶ H.P
  over : s ≫ H.π = t
  coord : ∀ (Z : Over S) (k : Z ⟶ V) (p : Z ⟶ H.P), p ≫ H.π = k ≫ t →
    ∃! g : Z ⟶ G, H.act (k ≫ s) g = p

namespace Frame
variable {H : Bundle G} {t : V ⟶ H.T} (d : Frame H t)
def val (k : U ⟶ V) (p : U ⟶ H.P) (e : p ≫ H.π = k ≫ t) :=
  (d.coord U k p e).choose
lemma spec (k : U ⟶ V) (p : U ⟶ H.P) (e) :
    H.act (k ≫ d.s) (d.val k p e) = p := (d.coord U k p e).choose_spec.1
lemma unique (k : U ⟶ V) (p : U ⟶ H.P) (e) (g) (h : H.act (k ≫ d.s) g = p) :
    g = d.val k p e := (d.coord U k p e).choose_spec.2 g h
lemma nat (m : W ⟶ U) (k : U ⟶ V) (p : U ⟶ H.P) (e) :
    m ≫ d.val k p e = d.val (m ≫ k) (m ≫ p) (by simp [e]) := by
  apply d.unique
  rw [Category.assoc,← H.natural,d.spec]
lemma act (k : U ⟶ V) (p : U ⟶ H.P) (e) g :
    d.val k (H.act p g) ((H.over p g).trans e) = d.val k p e * g := by
  symm
  apply d.unique
  rw [← H.mul,d.spec]
end Frame
variable {l : V ⟶ A} {r : V ⟶ B}
def translate (s : Frame x.data.toBundle (l ≫ x.along))
    (t : Frame y.data.toBundle (r ≫ y.along)) (g : V ⟶ G) : BundleIso x y V where
  l := l
  r := r
  app k p e := y.data.act (k ≫ t.s) ((k ≫ g) * s.val k p e)
  over k p e := by rw [y.data.over,Category.assoc,t.over]
  natural m k p e := by rw [y.data.natural,MonObj.comp_mul,s.nat]; simp
  action k p e z := by rw [s.act,y.data.mul,mul_assoc]
  bij := by
    intro Z k q e
    let h := (k ≫ g)⁻¹ * t.val k q e
    have eh : x.data.act (k ≫ s.s) h ≫ x.data.π = k ≫ l ≫ x.along := by
      rw [x.data.over,Category.assoc,s.over]
    refine ⟨_,⟨eh,?_⟩,?_⟩
    · rw [← s.unique _ _ eh h rfl,show (k ≫ g) * h = t.val k q e by simp [h],t.spec]
    · rintro p ⟨ep,hp⟩
      have he := t.unique k q e _ hp
      have hw : s.val k p ep = h := by unfold h; rw [← he,inv_mul_cancel_left]
      rw [← hw,s.spec]

lemma eval_ext {a b : BundleIso x y V} (hl : a.l = b.l) (hr : a.r = b.r)
    (s : Frame x.data.toBundle (a.l ≫ x.along)) (e e')
    (h : a.app (𝟙 V) s.s e = b.app (𝟙 V) s.s e') : a = b := by
  apply extIso hl hr
  intro Z k p ep ep'
  obtain ⟨g,hg,_⟩ := s.coord Z k p ep
  subst p
  rw [a.action _ _ (by simp [s.over]),b.action _ _ (by simp [s.over,hl])]
  congr 1
  have eq := congrArg (fun z => k ≫ z) h
  rw [a.natural,b.natural] at eq
  exact (show a.app k (k ≫ s.s) _ = a.app (k ≫ 𝟙 V) (k ≫ s.s) _ by congr 1).trans
    (eq.trans (by congr 1))

def Frame.pre {H : Bundle G} {t : V ⟶ H.T} (s : Frame H t)
    (k : U ⟶ V) {w : U ⟶ H.T} (e : k ≫ t = w) : Frame H w where
  s := k ≫ s.s
  over := by simp [s.over,e]
  coord Z a p h := by rw [← Category.assoc]; exact s.coord Z _ p (by simp [e,h])

lemma eval_translate (s : Frame x.data.toBundle (l ≫ x.along))
    (t : Frame y.data.toBundle (r ≫ y.along)) (g : V ⟶ G)
    (k : U ⟶ V) (e) : (translate s t g).app k (k ≫ s.s) e =
      y.data.act (k ≫ t.s) (k ≫ g) := by
  dsimp [translate]
  rw [← s.unique k _ e 1 (x.data.unit _),mul_one]

lemma eval_eq {a b : BundleIso x y V} (h : a = b) (p : V ⟶ x.data.P) e e' :
    a.app (𝟙 V) p e = b.app (𝟙 V) p e' := by subst b; rfl

/-- In the two frames an equivariant bijection is left translation by a unique group element. -/
lemma local_affine [IsAffineHom G.hom] (s : Frame x.data.toBundle (l ≫ x.along))
    (t : Frame y.data.toBundle (r ≫ y.along)) :
    ∃ (L : Over S) (π : L ⟶ V) (a : BundleIso x y L), IsAffineHom π.left ∧
      a.l = π ≫ l ∧ a.r = π ≫ r ∧ ∀ (U : Over S) (k : U ⟶ V) (b : BundleIso x y U),
      b.l = k ≫ l → b.r = k ≫ r → ∃! m : U ⟶ L, m ≫ π = k ∧ a.pre m = b := by
  let L := Over.mk (pullback.fst V.hom G.hom ≫ V.hom)
  let π : L ⟶ V := Over.homMk (pullback.fst _ _)
  let z : L ⟶ G := Over.homMk (pullback.snd _ _) pullback.condition.symm
  let a := translate (l := π ≫ l) (r := π ≫ r)
    (s.pre π (Category.assoc ..).symm) (t.pre π (Category.assoc ..).symm) z
  refine ⟨L,π,a,?_,rfl,rfl,?_⟩
  · change IsAffineHom (pullback.fst V.hom G.hom); exact MorphismProperty.pullback_fst _ _ (show IsAffineHom G.hom from inferInstance)
  intro U k b hl hr
  let p := k ≫ s.s
  have ep : p ≫ x.data.π = 𝟙 U ≫ b.l ≫ x.along := by simp [p,s.over,hl]
  let q := b.app (𝟙 U) p ep
  have eq : q ≫ y.data.π = k ≫ r ≫ y.along := by unfold q; rw [b.over,hr];simp
  obtain ⟨g,hg,hu⟩ := t.coord U k q eq
  let m : U ⟶ L := Over.homMk (pullback.lift k.left g.left ((Over.w k).trans (Over.w g).symm))
    (by simp [L,← Category.assoc])
  have hm : m ≫ π = k := Over.OverMorphism.ext (pullback.lift_fst ..)
  have hz : m ≫ z = g := Over.OverMorphism.ext (pullback.lift_snd ..)
  have app (n : U ⟶ L) (hn : n ≫ π = k) (e) :
      (a.pre n).app (𝟙 U) p e = y.data.act (k ≫ t.s) (n ≫ z) := by
    dsimp [BundleIso.pre,a]
    have he : n ≫ π ≫ s.s = p := by rw [← Category.assoc,hn]
    have w := eval_translate (l := π ≫ l) (r := π ≫ r)
      (s.pre π (Category.assoc ..).symm) (t.pre π (Category.assoc ..).symm) z n
      (by simp [translate,Frame.pre,s.over])
    simp only [Frame.pre,← Category.assoc,hn] at w
    exact Eq.trans (by congr 1) w
  refine ⟨m,⟨hm,?_⟩,?_⟩
  · symm
    apply eval_ext (by simp [a,translate,BundleIso.pre,← Category.assoc,hm,hl])
      (by simp [a,translate,BundleIso.pre,← Category.assoc,hm,hr])
      (s.pre k (by simp [hl])) ep (by simp [Frame.pre,a,BundleIso.pre,translate,← Category.assoc,hm];simp [s.over])
    exact (app m hm _).trans (by rw [hz];exact hg) |>.symm
  · rintro n ⟨hn,he⟩
    have nz : n ≫ z = g := hu _ ((app n hn (by simp [p,a,BundleIso.pre,translate,← Category.assoc,hn];simp [s.over])).symm.trans
      (eval_eq he p _ ep))
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun i => i.left) (hn.trans hm.symm)
    · exact congrArg (fun i => i.left) (nz.trans hz.symm)


open Specs.GeoVolumeTwo.RelSpec
variable {L : J → Over S} {π : ∀ i, L i ⟶ D i}
abbrev Relation (L : J → Over S) := ∀ {Z : Over S} {i j : J}, (Z ⟶ L i) → (Z ⟶ L j) → Prop
structure Transitions (f : ∀ i, D i ⟶ T) (π : ∀ i, L i ⟶ D i) where
  rel : Relation L
  base : ∀ {Z : Over S} {i j} {m : Z ⟶ L i} {n : Z ⟶ L j}, rel m n →
    m ≫ π i ≫ f i = n ≫ π j ≫ f j
  symm : ∀ {Z : Over S} {i j} {m : Z ⟶ L i} {n : Z ⟶ L j}, rel m n → rel n m
  trans : ∀ {Z : Over S} {i j k} {m : Z ⟶ L i} {n : Z ⟶ L j} {o : Z ⟶ L k},
    rel m n → rel n o → rel m o
  nat : ∀ {Z W : Over S} {i j} {m : Z ⟶ L i} {n : Z ⟶ L j}, rel m n →
    ∀ a : W ⟶ Z, rel (a ≫ m) (a ≫ n)
  lift : ∀ {Z : Over S} {i j} (m : Z ⟶ L i) (b : Z ⟶ D j), m ≫ π i ≫ f i = b ≫ f j →
    ∃! n : Z ⟶ L j, n ≫ π j = b ∧ rel m n

namespace Transitions
variable (d : Transitions f π)
/-- Express the graph on scheme points by recording the common structure map to S. -/
def raw {Z : Scheme.{u}} {i j} (m : Z ⟶ (L i).left) (n : Z ⟶ (L j).left) : Prop :=
  ∃ (s : Z ⟶ S) (hm : m ≫ (L i).hom = s) (hn : n ≫ (L j).hom = s),
    d.rel (Over.homMk (U := Over.mk s) m hm) (Over.homMk n hn)

lemma raw_iff {Z : Over S} {i j} (m : Z ⟶ L i) (n : Z ⟶ L j) :
    d.raw m.left n.left ↔ d.rel m n := by
  constructor
  · rintro ⟨s,hm,hn,h⟩
    have e : s = Z.hom := hm.symm.trans (Over.w m)
    cases e.symm
    exact h
  · intro h; exact ⟨Z.hom,Over.w m,Over.w n,h⟩

def datum (ha : ∀ i, IsAffineHom (π i).left) :
    DES02.Datum (fun i => (f i).left)
      (fun i => (⟨Over.mk (π i).left,ha i⟩ : Aff (D i).left)) where
  rel := fun {_ _ _} m n => d.raw m n
  base := by
    rintro Z i j m n ⟨s,hm,hn,h⟩
    exact congrArg (fun z => z.left) (d.base h)
  symm := by
    rintro Z i j m n ⟨s,hm,hn,h⟩
    exact ⟨s,hn,hm,d.symm h⟩
  trans := by
    rintro Z i j k m n o ⟨s,hm,hn,h⟩ ⟨t,hn',ho,g⟩
    have e := hn.symm.trans hn'
    cases e
    exact ⟨s,hm,ho,d.trans h g⟩
  natural := by
    rintro Z W i j m n ⟨s,hm,hn,h⟩ a
    exact ⟨a ≫ s,by rw [Category.assoc,hm],by rw [Category.assoc,hn],
      d.nat h (Over.homMk (U := Over.mk (a ≫ s)) a)⟩
  lift := by
    intro Z i j m b e
    change m ≫ (π i).left ≫ (f i).left = b ≫ (f j).left at e
    let U := Over.mk (m ≫ (L i).hom)
    let a : U ⟶ L i := Over.homMk m
    have hb : b ≫ (D j).hom = U.hom := by
      simpa [U] using congrArg (fun z => z ≫ T.hom) e.symm
    let c : U ⟶ D j := Over.homMk b hb
    obtain ⟨n,⟨he,hr⟩,hu⟩ := d.lift a c (Over.OverMorphism.ext e)
    refine ⟨n.left,⟨congrArg (fun z => z.left) he,(d.raw_iff a n).mpr hr⟩,?_⟩
    rintro w ⟨hw,h⟩
    change w ≫ (π j).left = b at hw
    let q : U ⟶ L j := Over.homMk w (by rw [← hb,← hw,Category.assoc,Over.w])
    exact congrArg (fun z => z.left) (hu q ⟨Over.OverMorphism.ext hw,(d.raw_iff a q).mp h⟩)

/-- Apply affine descent, using descent of closed subschemes when every local map is closed. -/
lemma descend (eff : Specs.GeoVolumeTwo.DES02.effective.{u,u+1})
    (hf : Covers f) (ha : ∀ i, IsAffineHom (π i).left) :
    ∃ (R : Over S) (r : R ⟶ T) (p : ∀ i, L i ⟶ R), IsAffineHom r.left ∧
      ((∀ i, IsClosedImmersion (π i).left) → IsClosedImmersion r.left) ∧
      Covers p ∧ (∀ i, p i ≫ r = π i ≫ f i) ∧
      ∀ {Z : Over S} {i j} (m : Z ⟶ L i) (n : Z ⟶ L j), d.rel m n ↔ m ≫ p i = n ≫ p j := by
  classical
  have H := eff.2.2.2.2.2 _ hf
  have ex : ∃ A : Aff T.left, Nonempty (DES02.Solution (d.datum ha) A) ∧
      ((∀ i, IsClosedImmersion (π i).left) → IsClosedImmersion A.obj.hom) := by
    by_cases h : ∀ i, IsClosedImmersion (π i).left
    · obtain ⟨A,Q,hc,_⟩ := H.2.2.2.2 _ (d.datum ha) h
      exact ⟨A,Q,fun _ => hc⟩
    · obtain ⟨A,Q⟩ := H.2.1 _ (d.datum ha)
      exact ⟨A,Q,fun e => (h e).elim⟩
  obtain ⟨A,⟨Q⟩,hc⟩ := ex
  let R := Over.mk (A.obj.hom ≫ T.hom)
  let r : R ⟶ T := Over.homMk A.obj.hom
  let p (i) : L i ⟶ R := Over.homMk (Q.p i) (by
    change Q.p i ≫ A.obj.hom ≫ T.hom = _
    rw [← Category.assoc,(Q.square i).w]
    change ((π i).left ≫ (f i).left) ≫ _ = _
    simp)
  refine ⟨R,r,p,A.property,hc,?_,fun i => Over.OverMorphism.ext (Q.square i).w,?_⟩
  · exact Precoverage.mem_coverings_of_isPullback _ hf A.obj.hom Q.p
      (fun i => (π i).left) Q.square
  · intro Z i j m n
    rw [← d.raw_iff]
    exact (Q.exactRel m.left n.left).trans
      ⟨fun h => Over.OverMorphism.ext h,fun h => congrArg (fun z => z.left) h⟩
end Transitions

lemma preserves_local (a : BundleIso x y T) (hf : Covers f)
    (h : ∀ i, (a.pre (f i)).Preserves) : a.Preserves := by
  intro U k p e
  apply sepOver hf k
  intro i Z m n w
  rw [← Category.assoc,a.natural]
  conv => rhs; rw [← Category.assoc]
  have ep : (m ≫ p) ≫ x.data.π = n ≫ (a.pre (f i)).l ≫ x.along := by
    rw [Category.assoc,e,← Category.assoc,w];simp [BundleIso.pre]
  have t := h i n _ ep
  exact Eq.trans (by dsimp [BundleIso.pre]; congr 2) t

theorem closed_locus [IsSeparated X.hom] (a : BundleIso x y R) :
    ∃ (C : Over S) (r : C ⟶ R), IsClosedImmersion r.left ∧
      ∀ (V : Over S) (k : V ⟶ R), (a.pre k).Preserves ↔ ∃ m : V ⟶ C, m ≫ r = k := by
  obtain ⟨J,D,f,hf,h⟩ := common x y a.l a.r
  choose L π hc hp using fun i => local_closed (a.pre (f i))
    (by simpa [BundleIso.pre] using (h i).1)
  have mon (i) : Mono (π i) := (Over.forget S).mono_of_mono_map (by
    change Mono (π i).left; infer_instance)
  have fac (i) (U : Over S) (m : U ⟶ D i) :
      (a.pre (m ≫ f i)).Preserves ↔ ∃ k : U ⟶ L i, k ≫ π i = m := by
    rw [← pre_comp]; exact hp i U m
  let d : Transitions f π := {
    rel := fun {_ i j} m n => m ≫ π i ≫ f i = n ≫ π j ≫ f j
    base := fun h => h
    symm := fun h => h.symm
    trans := fun h e => h.trans e
    nat := by intro Z W i j m n h b; rw [Category.assoc,Category.assoc,h]
    lift := by
      intro Z i j m b e
      have t : (a.pre (b ≫ f j)).Preserves := by
        rw [← e,← Category.assoc]; exact (fac i _ _).mpr ⟨m,rfl⟩
      obtain ⟨n,hn⟩ := (fac j _ _).mp t
      exact ⟨n,⟨hn,by rw [e,← Category.assoc n,hn]⟩,
        fun z hz => (cancel_mono (π j)).mp (hz.1.trans hn.symm)⟩ }
  obtain ⟨C,r,p,_,hr,hp',sq,_⟩ := d.descend DES02.effective hf
    (fun i => by infer_instance)
  have : IsClosedImmersion r.left := hr hc
  have : Mono r := (Over.forget S).mono_of_mono_map (by change Mono r.left;infer_instance)
  refine ⟨C,r,hr hc,fun V k => ⟨?_,?_⟩⟩
  · intro hk
    let m i := pullback.fst k (f i)
    let n i := pullback.snd k (f i)
    have w (i) : m i ≫ k = n i ≫ f i := pullback.condition
    choose b hb using fun i => (fac i _ (n i)).mp (by
      rw [← w,← pre_comp]; exact preserves_pre hk _)
    have eq (i) : (b i ≫ p i) ≫ r = m i ≫ k := by
      rw [Category.assoc,sq,← Category.assoc,hb,w]
    obtain ⟨z,hz,_⟩ := glue (pull_cover hf k) (fun i => b i ≫ p i) (by
      intro i j Z u v e
      apply (cancel_mono r).mp
      rw [Category.assoc u,Category.assoc v,eq,eq,← Category.assoc,← Category.assoc]
      rw [show u ≫ m i = v ≫ m j from e])
    exact ⟨z,sep (pull_cover hf k) (fun i => by rw [← Category.assoc,hz,eq])⟩
  · rintro ⟨m,rfl⟩
    rw [← pre_comp]
    apply preserves_pre
    apply preserves_local _ hp'
    intro i
    rw [pre_comp,sq]
    exact (fac i _ _).mpr ⟨𝟙 _,Category.id_comp _⟩

lemma app_congr {a : BundleIso x y V} {b : BundleIso x y W}
    {m : U ⟶ V} {n : U ⟶ W} (h : a.pre m = b.pre n)
    {p : U ⟶ x.data.P} {e e'} : a.app m p e = b.app n p e' := by
  have w := eval_eq h p (by simpa [BundleIso.pre] using e) (by simpa [BundleIso.pre] using e')
  dsimp [BundleIso.pre] at w
  exact Eq.trans (by congr 1) (w.trans (by congr 1))

lemma sepIso (hf : Covers f) {a b : BundleIso x y T}
    (h : ∀ i, a.pre (f i) = b.pre (f i)) : a = b := by
  apply extIso (sep hf (fun i => congrArg BundleIso.l (h i)))
    (sep hf (fun i => congrArg BundleIso.r (h i)))
  intro Z k p e e'
  apply sepOver hf k
  intro i W m n w
  rw [a.natural,b.natural]
  exact app_congr (by rw [w,← pre_comp,← pre_comp,h])

/-- Glue the forward maps and their unique preimages separately on generalized points. -/
lemma glueIso (hf : Covers f) (l : T ⟶ A) (r : T ⟶ B)
    (a : ∀ i, BundleIso x y (D i))
    (hl : ∀ i, (a i).l = f i ≫ l) (hr : ∀ i, (a i).r = f i ≫ r)
    (h : ∀ {Z : Over S} {i j} (m : Z ⟶ D i) (n : Z ⟶ D j),
      m ≫ f i = n ≫ f j → (a i).pre m = (a j).pre n) :
    ∃ b : BundleIso x y T, b.l = l ∧ b.r = r ∧ ∀ i, b.pre (f i) = a i := by
  have ep {V : Over S} {k : V ⟶ T} {p : V ⟶ x.data.P}
      (e : p ≫ x.data.π = k ≫ l ≫ x.along) {i} {Z : Over S}
      {m : Z ⟶ V} {n : Z ⟶ D i} (w : m ≫ k = n ≫ f i) :
      (m ≫ p) ≫ x.data.π = n ≫ (a i).l ≫ x.along := by
    rw [Category.assoc,e,← Category.assoc,w,hl];simp
  have ex (V : Over S) (k : V ⟶ T) (p : V ⟶ x.data.P) (e : p ≫ x.data.π = k ≫ l ≫ x.along) :
      ∃ q : V ⟶ y.data.P, ∀ i (Z : Over S) (m : Z ⟶ V) (n : Z ⟶ D i)
        (w : m ≫ k = n ≫ f i), m ≫ q = (a i).app n (m ≫ p) (ep e w) := by
    apply glueOver hf k
    intro i j Z m n w Y g n' w'
    rw [(a i).natural]
    have eq : (g ≫ n) ≫ f i = n' ≫ f j := by rw [← w',Category.assoc,Category.assoc,w]
    exact (app_congr (h _ _ eq) (e' := by rw [Category.assoc,ep e w,hl,hl];simp [← Category.assoc,eq])).trans (by congr 1)
  choose F H using ex
  have inj {V : Over S} (k : V ⟶ T) p p' e e' (he : F V k p e = F V k p' e') : p = p' := by
    apply sepOver hf k
    intro i Z m n w
    have he' := congrArg (fun z => m ≫ z) he
    rw [H _ _ _ _ i Z m n w,H _ _ _ _ i Z m n w] at he'
    exact ((a i).bij n _ ((a i).over _ _ (ep e' w))).unique ⟨_,he'⟩ ⟨_,rfl⟩
  let b : BundleIso x y T := {
    l := l
    r := r
    app := fun {V} => F V
    over := by
      intro V k p e
      apply sepOver hf k
      intro i Z m n w
      rw [← Category.assoc,H _ _ _ _ i Z m n w,(a i).over,hr,← Category.assoc m k,w];simp
    natural := by
      intro V W g k p e
      apply sepOver hf (g ≫ k)
      intro i Z m n w
      rw [← Category.assoc,H _ _ _ _ i Z _ n ((Category.assoc ..).trans w),H _ _ _ _ i Z m n w]
      congr 1
    action := by
      intro V k p e g
      apply sepOver hf k
      intro i Z m n w
      rw [H _ _ _ _ i Z m n w,y.data.natural,H _ _ _ _ i Z m n w,← (a i).action]
      congr 1
      exact x.data.natural _ _ _
    bij := by
      intro V k q e
      let pred := fun i (Z : Over S) (m : Z ⟶ V) (n : Z ⟶ D i) (w : m ≫ k = n ≫ f i) =>
        (a i).bij n (m ≫ q) (by rw [Category.assoc,e,← Category.assoc,w,hr];simp)
      let P := fun i Z m n w => (pred i Z m n w).choose
      have HP i Z m n w : ∃ e, (a i).app n (P i Z m n w) e = m ≫ q :=
        (pred i Z m n w).choose_spec.1
      obtain ⟨p,hp⟩ := glueOver hf k P (by
        intro i j Z m n w Y g n' w'
        apply (pred j Y _ n' w').choose_spec.2
        obtain ⟨e₀,h₀⟩ := HP i Z m n w
        have eq : (g ≫ n) ≫ f i = n' ≫ f j := by rw [← w',Category.assoc,Category.assoc,w]
        refine ⟨by rw [Category.assoc,e₀,hl,hl,← Category.assoc g n];simp [← Category.assoc,eq],?_⟩
        exact (app_congr (h _ _ eq).symm (e' := by simp [e₀])).trans
          (((a i).natural g n _ e₀).symm.trans (by rw [h₀,Category.assoc])))
      have pe : p ≫ x.data.π = k ≫ l ≫ x.along := by
        apply sepOver hf k
        intro i Z m n w
        rw [← Category.assoc,hp i Z m n w,(HP i Z m n w).choose,hl,← Category.assoc m k,w];simp
      have pq : F V k p pe = q := by
        apply sepOver hf k
        intro i Z m n w
        rw [H _ _ _ _ i Z m n w]
        exact Eq.trans (by congr 1;exact hp i Z m n w) (HP i Z m n w).choose_spec
      exact ⟨p,⟨pe,pq⟩,fun p' ⟨e',h'⟩ => inj k _ _ e' pe (h'.trans pq.symm)⟩ }
  refine ⟨b,rfl,rfl,fun i => extIso (hl i).symm (hr i).symm ?_⟩
  intro Z k p e e'
  have t := H Z (k ≫ f i) p (by simpa [b,BundleIso.pre] using e) i Z (𝟙 Z) k (Category.id_comp _)
  rw [Category.id_comp] at t
  exact t.trans (by congr 1)

/-- Descend the local copies of the group using equality of their induced isomorphisms on overlaps. -/
lemma affine_family [IsAffineHom G.hom] (x : Object G X A) (y : Object G X B)
    (l : T ⟶ A) (r : T ⟶ B) :
    ∃ (R : Over S) (ρ : R ⟶ T) (b : BundleIso x y R), IsAffineHom ρ.left ∧
      b.l = ρ ≫ l ∧ b.r = ρ ≫ r ∧ ∀ (U : Over S) (k : U ⟶ T) (c : BundleIso x y U),
      c.l = k ≫ l → c.r = k ≫ r → ∃! m : U ⟶ R, m ≫ ρ = k ∧ b.pre m = c := by
  obtain ⟨J,D,f,hf,ht⟩ := common x y l r
  have frames (i) : Nonempty (Frame x.data.toBundle ((f i ≫ l) ≫ x.along)) ∧
      Nonempty (Frame y.data.toBundle ((f i ≫ r) ≫ y.along)) := by
    rw [Category.assoc,Category.assoc]
    obtain ⟨⟨s,hs,es⟩,⟨t,ht,et⟩⟩ := ht i
    exact ⟨⟨⟨s,hs,es⟩⟩,⟨⟨t,ht,et⟩⟩⟩
  choose L π a ha hl hr hu using fun i => local_affine
    (x := x) (y := y) (l := f i ≫ l) (r := f i ≫ r)
    (frames i).1.some (frames i).2.some
  let d : Transitions f π := {
    rel := fun {_ i j} m n => m ≫ π i ≫ f i = n ≫ π j ≫ f j ∧ (a i).pre m = (a j).pre n
    base := fun h => h.1
    symm := fun h => ⟨h.1.symm,h.2.symm⟩
    trans := fun h e => ⟨h.1.trans e.1,h.2.trans e.2⟩
    nat := by
      intro Z W i j m n h g
      exact ⟨by rw [Category.assoc,Category.assoc,h.1],by rw [← pre_comp,← pre_comp,h.2]⟩
    lift := by
      intro Z i j m k e
      have u := hu j Z k ((a i).pre m)
        (by simp [BundleIso.pre,hl,← Category.assoc];rw [← Category.assoc] at e;rw [e])
        (by simp [BundleIso.pre,hr,← Category.assoc];rw [← Category.assoc] at e;rw [e])
      obtain ⟨n,⟨hn,en⟩,un⟩ := u
      exact ⟨n,⟨hn,by rw [← Category.assoc n,hn,e],en.symm⟩,
        fun z hz => un z ⟨hz.1,hz.2.2.symm⟩⟩ }
  obtain ⟨R,ρ,p,hρ,_,hp,sq,rel⟩ := d.descend DES02.effective hf ha
  obtain ⟨b,bl,br,hb⟩ := glueIso hp (ρ ≫ l) (ρ ≫ r) a
    (fun i => by rw [hl,← Category.assoc (p i),sq,Category.assoc])
    (fun i => by rw [hr,← Category.assoc (p i),sq,Category.assoc])
    (fun m n h => ((rel m n).mpr h).2)
  have inj {V : Over S} {u v : V ⟶ R} (e : u ≫ ρ = v ≫ ρ) (h : b.pre u = b.pre v) : u = v := by
    apply sepOver hp u
    intro i Z m n w
    apply sepOver hp (m ≫ v)
    intro j W g o w'
    have w₁ : (g ≫ n) ≫ p i = o ≫ p j := by
      apply (rel _ _).mp
      constructor
      · rw [← sq,← sq,← Category.assoc,← Category.assoc o,Category.assoc g n,← w,← w']
        simp [e]
      · rw [← hb,← hb,pre_comp,pre_comp,Category.assoc g n,← w,← w',
          ← pre_comp,← pre_comp,← pre_comp,← pre_comp,h]
    rw [w,← Category.assoc,w₁,w']
  refine ⟨R,ρ,b,hρ,bl,br,?_⟩
  intro U k c cl cr
  let m i := pullback.fst k (f i)
  let n i := pullback.snd k (f i)
  have w (i) : m i ≫ k = n i ≫ f i := pullback.condition
  choose z hz he using fun i => hu i _ (n i) (c.pre (m i))
    (by simp only [BundleIso.pre,cl,← Category.assoc,w])
    (by simp only [BundleIso.pre,cr,← Category.assoc,w])
  let v i := z i ≫ p i
  have hv i : v i ≫ ρ = m i ≫ k := by unfold v;rw [Category.assoc,sq,← Category.assoc,(hz i).1,w]
  have ev i : b.pre (v i) = c.pre (m i) := by unfold v;rw [← pre_comp,hb,(hz i).2]
  obtain ⟨u,hux,_⟩ := glue (pull_cover hf k) v (by
    intro i j Z g g' e
    change g ≫ m i = g' ≫ m j at e
    apply inj
    · rw [Category.assoc,Category.assoc g',hv,hv,← Category.assoc,← Category.assoc g',e]
    · rw [← pre_comp b (v i) g,← pre_comp b (v j) g',ev,ev,pre_comp,pre_comp,e])
  have uρ : u ≫ ρ = k := sep (pull_cover hf k) (fun i => by rw [← Category.assoc,hux,hv])
  have bu : b.pre u = c := sepIso (pull_cover hf k) (fun i => by rw [pre_comp,hux,ev])
  exact ⟨u,⟨uρ,bu⟩,fun z h => inj (h.1.trans uρ.symm) (h.2.trans bu.symm)⟩

/-- Relative Isom for two objects on the same scheme. The maps to T
are fixed in the universal property, and the closed locus tests preservation
after every further base change. -/
theorem relative [IsAffineHom G.hom] [IsSeparated X.hom] (x y : Object G X T) :
    ∃ (R : Over S) (ρ : R ⟶ T) (a : BundleIso x y R), IsAffineHom ρ.left ∧
      a.l = ρ ∧ a.r = ρ ∧
      (∀ (V : Over S) (k : V ⟶ T) (b : BundleIso x y V), b.l = k → b.r = k →
        ∃! m : V ⟶ R, m ≫ ρ = k ∧ a.pre m = b) ∧
      ∃ (C : Over S) (i : C ⟶ R) (d : DiagPoint x y C),
        IsClosedImmersion i.left ∧ forgetPoint d = a.pre i ∧
        ∀ (V : Over S) (k : V ⟶ T) (b : DiagPoint x y V), b.l = k → b.r = k →
          ∃! m : V ⟶ C, m ≫ i ≫ ρ = k ∧ d.pre m = b := by
  obtain ⟨R,ρ,a,ha,hl,hr,hu⟩ := affine_family x y (𝟙 T) (𝟙 T)
  simp only [Category.comp_id] at hl hr hu
  obtain ⟨C,i,hc,hi⟩ := closed_locus a
  have : Mono i := (Over.forget S).mono_of_mono_map (by change Mono i.left; infer_instance)
  obtain ⟨d,hd⟩ := liftPoint _ ((hi C i).mpr ⟨𝟙 _,Category.id_comp i⟩)
  refine ⟨R,ρ,a,ha,hl,hr,hu,C,i,d,hc,hd,?_⟩
  intro V k b bl br
  obtain ⟨n,⟨hn,en⟩,un⟩ := hu V k (forgetPoint b) bl br
  obtain ⟨m,rfl⟩ := (hi V n).mp (by rw [en]; exact b.iso.hom.preserve)
  refine ⟨m,⟨by rw [← Category.assoc,hn],forget_injective ?_⟩,?_⟩
  · rw [forget_pre,hd,pre_comp,en]
  · rintro z ⟨hz,ez⟩
    apply (cancel_mono i).mp
    exact un _ ⟨by rw [Category.assoc,hz],by rw [← pre_comp,← hd,← forget_pre,ez]⟩

theorem diagonal : Specs.GeoVolumeTwo.DesDiagonal.diagonal.{u} := by
  intro S G X _ _ _ _ _ A B x y
  let T := Over.mk (pullback.fst A.hom B.hom ≫ A.hom)
  let l : T ⟶ A := Over.homMk (pullback.fst _ _)
  let r : T ⟶ B := Over.homMk (pullback.snd _ _) pullback.condition.symm
  obtain ⟨R,ρ,b,hρ,hl,hr,hu⟩ := affine_family x y l r
  have ext {V : Over S} {f g : V ⟶ T} (h : f ≫ l = g ≫ l) (e : f ≫ r = g ≫ r) :
      f = g := Over.OverMorphism.ext (pullback.hom_ext (congrArg (fun z => z.left) h)
        (congrArg (fun z => z.left) e))
  have bij (V : Over S) : Function.Bijective (fun m : V ⟶ R => b.pre m) := by
    constructor
    · intro m n h
      have el : n ≫ ρ ≫ l = m ≫ ρ ≫ l := by rw [← hl];exact congrArg BundleIso.l h.symm
      have er : n ≫ ρ ≫ r = m ≫ ρ ≫ r := by rw [← hr];exact congrArg BundleIso.r h.symm
      have w : n ≫ ρ = m ≫ ρ := ext (by simpa using el) (by simpa using er)
      exact (hu V (m ≫ ρ) (b.pre m) (by simp [BundleIso.pre,hl])
        (by simp [BundleIso.pre,hr])).unique ⟨rfl,rfl⟩ ⟨w,h.symm⟩
    · intro c
      let k : V ⟶ T := Over.homMk (pullback.lift c.l.left c.r.left
        ((Over.w c.l).trans (Over.w c.r).symm)) (by simp [T,← Category.assoc])
      obtain ⟨m,⟨_,hm⟩,_⟩ := hu V k c (Over.OverMorphism.ext (pullback.lift_fst ..).symm)
        (Over.OverMorphism.ext (pullback.lift_snd ..).symm)
      exact ⟨m,hm⟩
  refine ⟨R,b,?_,bij,?_⟩
  · have he : pullback.lift b.l.left b.r.left ((Over.w b.l).trans (Over.w b.r).symm) = ρ.left :=
      pullback.hom_ext ((pullback.lift_fst ..).trans (congrArg (fun z => z.left) hl))
        ((pullback.lift_snd ..).trans (congrArg (fun z => z.left) hr))
    rw [he]; exact hρ
  · obtain ⟨C,i,hc,hi⟩ := closed_locus b
    have : Mono i := (Over.forget S).mono_of_mono_map (by change Mono i.left;infer_instance)
    obtain ⟨d,hd,hb⟩ := closed_rep b bij i hi
    exact ⟨C,i,d,hc,hd,hi,hb⟩

end GeoVolumeTwo.DesDiagonal
