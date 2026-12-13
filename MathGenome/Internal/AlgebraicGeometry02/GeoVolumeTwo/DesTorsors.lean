import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesFlatLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesTorsors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StackData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Stacks GeoVolumeTwo.Stacks.Object
open MonObj GrpObj ModObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.DesTorsors
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : Scheme.{u}} {T U V W G X : Over S} [GrpObj G] [ModObj G X]

abbrev J (S : Scheme.{u}) := Descent.fpqcTopologyOver S

lemma refineCover {R : Sieve T} (h : R ∈ J S T) :
    ∃ (I : Type (u+1)) (B : I → Over S) (f : ∀ i, B i ⟶ T),
      Presieve.ofArrows _ (fun i => (f i).left) ∈ Scheme.fpqcPrecoverage T.left ∧
      ∀ i, R (f i) := by
  change Sieve.overEquiv T R ∈ Scheme.fpqcPrecoverage.toGrothendieck T.left at h
  obtain ⟨L,hL,le⟩ := Scheme.fpqcPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp h
  refine ⟨L.category, fun i => Over.mk (i.obj.hom ≫ T.hom),
    fun i => Over.homMk i.obj.hom, ?_, ?_⟩
  · rwa [← Presieve.ofArrows_category L] at hL
  · intro i
    have hh := le _ _ i.property
    have eq := (Sieve.overEquiv T).symm_apply_apply R
    exact (show (Sieve.overEquiv T).symm (Sieve.overEquiv T R) ≤ R from eq.le) (Over.homMk i.obj.hom : Over.mk (i.obj.hom ≫ T.hom) ⟶ T) hh

lemma fppf_le {R : Sieve T} (h : R ∈ Descent.fppfTopologyOver S T) : R ∈ J S T :=
  Scheme.fppfTopology_le_fpqcTopology _ h

lemma local_ext {R : Sieve T} (h : R ∈ J S T) {a b : T ⟶ U}
    (e : ∀ (V : Over S) (k : V ⟶ T), R k → k ≫ a = k ≫ b) : a = b := by
  obtain ⟨I,B,f,hf,m⟩ := refineCover h
  exact Over.OverMorphism.ext (DES02.ext_fpqc _ hf fun i =>
    congrArg (fun t => t.left) (e _ _ (m i)))

lemma glue {R : Sieve T} (h : R ∈ J S T)
    (a : ∀ (V : Over S) (k : V ⟶ T), R k → (V ⟶ U))
    (nat : ∀ V k e (W : Over S) (l : W ⟶ V),
      l ≫ a V k e = a W (l ≫ k) (R.downward_closed e l)) :
    ∃ b : T ⟶ U, ∀ V k e, k ≫ b = a V k e := by
  obtain ⟨I,B,f,hf,m⟩ := refineCover h
  have compat (i j : I) (Z : Scheme.{u}) (x : Z ⟶ (B i).left) (y : Z ⟶ (B j).left)
      (e : x ≫ (f i).left = y ≫ (f j).left) :
      x ≫ (a _ _ (m i)).left = y ≫ (a _ _ (m j)).left := by
    let W := Over.mk (x ≫ (B i).hom)
    let l : W ⟶ B i := Over.homMk x
    let r : W ⟶ B j := Over.homMk y (by
      change _ = x ≫ (B i).hom
      rw [← Over.w (f i), ← Over.w (f j), ← Category.assoc, ← Category.assoc, e])
    have eq : l ≫ f i = r ≫ f j := Over.OverMorphism.ext e
    have t : l ≫ a _ _ (m i) = r ≫ a _ _ (m j) := by
      rw [nat, nat]; congr 1
    exact congrArg (fun t => t.left) t
  obtain ⟨b,hb,_⟩ := DES02.amalgamate _ hf (fun i => (a _ _ (m i)).left) compat
  have w : b ≫ U.hom = T.hom := by
    apply DES02.ext_fpqc _ hf
    intro i
    rw [← Category.assoc, hb, Over.w, Over.w]
  let c : T ⟶ U := Over.homMk b w
  have hc (i : I) : f i ≫ c = a _ _ (m i) := Over.OverMorphism.ext (hb i)
  have cov : Sieve.ofArrows B f ∈ J S T := by
    rw [J, Descent.fpqcTopologyOver, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact Precoverage.generate_mem_toGrothendieck hf
  refine ⟨c, fun V k e => ?_⟩
  apply local_ext ((J S).pullback_stable k cov)
  rintro W l ⟨A,r,_,⟨i⟩,eq⟩
  change r ≫ f i = l ≫ k at eq
  rw [← Category.assoc, ← eq, Category.assoc, hc, nat, nat]
  congr 1

variable (D : Bundle G)

lemma trivialRefine {f : U ⟶ D.T} (h : D.TrivialOn f) (k : V ⟶ U) :
    D.TrivialOn (k ≫ f) := by
  obtain ⟨s,hs,t⟩ := h
  exact ⟨k ≫ s, by rw [Category.assoc, hs], fun W l p hp => by
    rw [← Category.assoc]
    exact t W (l ≫ k) p (hp.trans (Category.assoc ..).symm)⟩

lemma trivialCover (h : D.Principal) :
    ∃ R : Sieve D.T, R ∈ J S D.T ∧ ∀ {V} (k : V ⟶ D.T), R k → D.TrivialOn k := by
  refine ⟨_, fppf_le h, ?_⟩
  rintro V k ⟨W,l,j,t,rfl⟩
  exact trivialRefine D t l

lemma orbitLocal {p q : V ⟶ D.P} (eq : p ≫ D.π = q ≫ D.π)
    (t : D.TrivialOn (p ≫ D.π)) : ∃! g : V ⟶ G, D.act p g = q := by
  obtain ⟨s,hs,o⟩ := t
  obtain ⟨a,ha,_⟩ := o V (𝟙 _) p (Category.id_comp _).symm
  obtain ⟨b,hb,h⟩ := o V (𝟙 _) q (eq.symm.trans (Category.id_comp _).symm)
  refine ⟨a⁻¹ * b, by dsimp; rw [← ha, D.mul, mul_inv_cancel_left, hb], ?_⟩
  intro c hc
  exact (inv_mul_eq_iff_eq_mul.mpr (h (a * c) (by dsimp; rw [← D.mul, ha, hc])).symm).symm

lemma orbitGlue (p q : V ⟶ D.P) {L : Sieve V} (cov : L ∈ J S V)
    (loc : ∀ W (k : W ⟶ V), L k → ∃! g : W ⟶ G, D.act (k ≫ p) g = k ≫ q) :
    ∃! g : V ⟶ G, D.act p g = q := by
  choose a ha ua using fun W k e => (show ∃ g, D.act (k ≫ p) g = k ≫ q ∧ ∀ y, D.act (k ≫ p) y = k ≫ q → y = g from loc W k e)
  obtain ⟨b,hb⟩ := glue cov a (by
    intro W k e A l
    apply ua
    rw [Category.assoc, ← D.natural, ha, Category.assoc])
  refine ⟨b, local_ext cov (fun W k e => by rw [D.natural, hb W k e, ha]), ?_⟩
  intro g hg
  apply local_ext cov
  intro W k e
  rw [hb W k e]
  apply ua
  rw [← D.natural, hg]

lemma orbit (h : D.Principal) (p q : V ⟶ D.P) (eq : p ≫ D.π = q ≫ D.π) :
    ∃! g : V ⟶ G, D.act p g = q := by
  obtain ⟨R,c,t⟩ := trivialCover D h
  let L := R.pullback (p ≫ D.π)
  have cov : L ∈ J S V := (J S).pullback_stable _ c
  have loc (W : Over S) (k : W ⟶ V) (e : L k) :
      ∃! g : W ⟶ G, D.act (k ≫ p) g = k ≫ q :=
    orbitLocal D (by rw [Category.assoc, eq, Category.assoc])
      (by rw [Category.assoc]; exact t _ e)
  exact orbitGlue D p q cov loc

lemma localProperty (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hg : P G.hom) (f : U ⟶ D.T) (t : D.TrivialOn f) :
    P (pullback.snd D.π.left f.left) := by
  obtain ⟨s,hs,o⟩ := t
  let A := pullback G.hom U.hom
  let a : A ⟶ G.left := pullback.fst _ _
  let b : A ⟶ U.left := pullback.snd _ _
  let B := Over.mk (b ≫ U.hom)
  let i : B ⟶ U := Over.homMk b
  let j : B ⟶ G := Over.homMk a pullback.condition
  let r := D.act (i ≫ s) j
  have w : r ≫ D.π = i ≫ f := by rw [show r = _ from rfl, D.over, Category.assoc, hs]
  have spec {Z : Scheme.{u}} (x : Z ⟶ D.P.left) (y : Z ⟶ U.left)
      (e : x ≫ D.π.left = y ≫ f.left) :
      ∃! l : Z ⟶ A, l ≫ r.left = x ∧ l ≫ b = y := by
    let C := Over.mk (y ≫ U.hom)
    let k : C ⟶ U := Over.homMk y
    let p : C ⟶ D.P := Over.homMk x (by
      change _ = y ≫ U.hom
      rw [← Over.w D.π, ← Over.w f, ← Category.assoc, ← Category.assoc, e])
    obtain ⟨g,hg,ug⟩ := o C k p (Over.OverMorphism.ext e)
    let l : Z ⟶ A := pullback.lift g.left y (Over.w g)
    have lb : l ≫ b = y := pullback.lift_snd ..
    let m : C ⟶ B := Over.homMk l (by
      change l ≫ b ≫ U.hom = y ≫ U.hom
      rw [← Category.assoc, lb])
    have mi : m ≫ i = k := Over.OverMorphism.ext lb
    have mj : m ≫ j = g := Over.OverMorphism.ext (pullback.lift_fst ..)
    have mr : m ≫ r = p := by
      unfold r
      rw [D.natural, ← Category.assoc, mi, mj, hg]
    refine ⟨l, ⟨congrArg (fun t => t.left) mr,lb⟩, ?_⟩
    rintro n ⟨hn,en⟩
    let d : C ⟶ B := Over.homMk n (by
      change n ≫ b ≫ U.hom = y ≫ U.hom
      rw [← Category.assoc, en])
    have di : d ≫ i = k := Over.OverMorphism.ext en
    have dr : d ≫ r = p := Over.OverMorphism.ext hn
    unfold r at dr
    rw [D.natural, ← Category.assoc, di] at dr
    apply pullback.hom_ext
    · exact congrArg (fun t => t.left) ((ug _ dr).trans mj.symm)
    · exact en.trans lb.symm
  have sq : IsPullback r.left b D.π.left f.left := by
    refine IsPullback.mk' (congrArg (fun t => t.left) w) ?_ ?_
    · intro Z l n e d
      exact (spec (l ≫ r.left) (l ≫ b) (by
        rw [Category.assoc, Category.assoc, show r.left ≫ D.π.left = b ≫ f.left from
          congrArg (fun t => t.left) w])).unique ⟨rfl,rfl⟩ ⟨e.symm,d.symm⟩
    · exact fun _ x y e => (spec x y e).exists
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := P) sq.isoPullback.hom,
    sq.isoPullback_hom_snd]
  exact MorphismProperty.pullback_snd _ _ hg

theorem geometry : Specs.GeoVolumeTwo.DesTorsors.geometry.{u} := by
  intro S G grp sm aff D h
  obtain ⟨R,c,t⟩ := trivialCover D h
  obtain ⟨I,B,f,hf,m⟩ := refineCover c
  have sur : Surjective G.hom := by
    let a : Over.mk (𝟙 S) ⟶ G := 1
    have : Surjective (a.left ≫ G.hom) := by
      rw [Over.w]; exact inferInstanceAs (Surjective (𝟙 S))
    exact Surjective.of_comp a.left G.hom
  refine ⟨DesFlatLocal.affine_of_cover _ hf _ (fun i =>
    localProperty D (@IsAffineHom) aff _ (t _ (m i))),
    DesFlatLocal.of_single_descent _ hf (@Smooth) _ (fun i =>
    localProperty D (@Smooth) sm _ (t _ (m i))),
    DesFlatLocal.of_single_descent _ hf (@Surjective) _ (fun i =>
    localProperty D (@Surjective) sur _ (t _ (m i))),
    fun _ et => DesFlatLocal.of_single_descent _ hf (@Etale) _ (fun i =>
    localProperty D (@Etale) et _ (t _ (m i))), ?_, fun p q e => orbit D h p q e⟩
  exact ⟨𝟙 _, Category.id_comp _, fun V k p e =>
    orbit D h _ _ (by rw [Category.comp_id, e])⟩

variable {I : Type (u+1)} {B : I → Over S} {f : ∀ i, B i ⟶ T}
  {x y : Object G X T}

lemma eval_heq {x' y' : Object G X T} {a : Map x y} {b : Map x' y'}
    (hx : x = x') (hy : y = y') (ha : HEq a b)
    (i : V ⟶ T) {p : V ⟶ x.data.P} {p' : V ⟶ x'.data.P}
    {e e'} (h : HEq p p') : HEq (a.app i p e) (b.app i p' e') := by
  subst x' y'
  cases ha
  cases h
  rfl

lemma ext_map (c : Sieve.ofArrows B f ∈ J S T) {a b : Map x y}
    (e : ∀ i, a.pre (f i) = b.pre (f i)) : a = b := by
  apply Map.ext
  intro V h p hp
  apply local_ext ((J S).pullback_stable h c)
  rintro W k ⟨A,l,_,⟨i⟩,eq⟩
  change l ≫ f i = k ≫ h at eq
  rw [a.natural, b.natural]
  have u : (k ≫ p) ≫ x.data.π = l ≫ (pull (f i) x).along := by
    simp only [pull, Category.assoc, hp, ← Category.assoc l, eq]
  have v := congrArg (fun m : Map (pull (f i) x) (pull (f i) y) =>
    m.app l (k ≫ p) u) (e i)
  exact (eq_of_heq (a.app_eq eq.symm HEq.rfl)).trans
    (v.trans (eq_of_heq (b.app_eq eq HEq.rfl)))

lemma glue_map (c : Sieve.ofArrows B f ∈ J S T)
    (a : ∀ i, Map (pull (f i) x) (pull (f i) y))
    (compat : ∀ i j (V : Over S) (g : V ⟶ B i) (h : V ⟶ B j),
      g ≫ f i = h ≫ f j → HEq ((a i).pre g) ((a j).pre h)) :
    ∃ b : Map x y, ∀ i, b.pre (f i) = a i := by
  have loc (V : Over S) (h : V ⟶ T) (p : V ⟶ x.data.P) (hp : p ≫ x.data.π = h ≫ x.along) :
      ∃ q : V ⟶ y.data.P, ∀ (W : Over S) (k : W ⟶ V) (i : I) (g : W ⟶ B i)
        (_ : g ≫ f i = k ≫ h) (e), k ≫ q = (a i).app g (k ≫ p) e := by
    let R := (Sieve.ofArrows B f).pullback h
    have fac (W : Over S) (k : W ⟶ V) (e : R k) : ∃ i, ∃ g : W ⟶ B i, g ≫ f i = k ≫ h := by
      obtain ⟨A,g,_,⟨i⟩,eq⟩ := e
      exact ⟨i,g,eq⟩
    choose idx r hr using fac
    have pe (W : Over S) (k : W ⟶ V) (e : R k) :
        (k ≫ p) ≫ x.data.π = r W k e ≫ (pull (f (idx W k e)) x).along := by
      simp only [pull, Category.assoc, hp, ← Category.assoc (r W k e), hr]
    let b := fun W k e => (a (idx W k e)).app (r W k e) (k ≫ p) (pe W k e)
    have ev (W : Over S) (k : W ⟶ V) (e : R k) (i : I) (g : W ⟶ B i)
        (d : g ≫ f i = k ≫ h) (u) : b W k e = (a i).app g (k ≫ p) u := by
      have eq := (hr W k e).trans d.symm
      have hx (z : Object G X T) : pull (r W k e) (pull (f (idx W k e)) z) =
          pull g (pull (f i) z) := by rw [pullComp, pullComp, eq]
      have v := eval_heq (hx x) (hx y) (compat _ _ W _ _ eq) (𝟙 W)
        (p := k ≫ p) (p' := k ≫ p)
        (e := by rw [Category.id_comp]; exact pe W k e)
        (e' := by rw [Category.id_comp]; exact u) HEq.rfl
      simpa only [Map.pre, Category.id_comp, b] using eq_of_heq v
    obtain ⟨q,hq⟩ := glue (U := y.data.P) ((J S).pullback_stable h c) b (by
      intro W k e A l
      unfold b
      rw [Map.natural]
      have eq : (l ≫ r W k e) ≫ f (idx W k e) = (l ≫ k) ≫ h := by
        rw [Category.assoc, hr, Category.assoc]
      simp only [Category.assoc]
      exact (ev A _ _ _ _ eq _).symm)
    refine ⟨q, fun W k i g d u => ?_⟩
    have e : R k := ⟨_,g,_,Presieve.ofArrows.mk i,d⟩
    exact (hq W k e).trans (ev W k e i g d u)
  choose q hq using loc
  have pe {V : Over S} {h : V ⟶ T} {p : V ⟶ x.data.P} (hp : p ≫ x.data.π = h ≫ x.along)
      {W : Over S} {k : W ⟶ V} {i : I} {g : W ⟶ B i} (d : g ≫ f i = k ≫ h) :
      (k ≫ p) ≫ x.data.π = g ≫ (pull (f i) x).along := by
    simp only [pull, Category.assoc, hp, ← Category.assoc g, d]
  let b : Map x y := {
    app := fun {V} => q V
    over := by
      intro V h p hp
      apply local_ext ((J S).pullback_stable h c)
      rintro W k ⟨A,l,_,⟨i⟩,eq⟩
      change l ≫ f i = k ≫ h at eq
      rw [← Category.assoc, hq V h p hp W k i l eq (pe hp eq), (a i).over]
      simp only [pull, ← Category.assoc, eq]
    natural := by
      intro V W k h p hp
      apply local_ext ((J S).pullback_stable (k ≫ h) c)
      rintro A l ⟨C,r,_,⟨i⟩,eq⟩
      change r ≫ f i = l ≫ k ≫ h at eq
      have d := eq.trans (Category.assoc ..).symm
      rw [← Category.assoc, hq _ _ _ hp _ _ _ _ d (pe hp d),
        hq _ _ _ _ _ _ _ _ eq (pe (by rw [Category.assoc,hp,Category.assoc]) eq)]
      simp only [Category.assoc]
    action := by
      intro V h p hp g
      apply local_ext ((J S).pullback_stable h c)
      rintro W k ⟨A,l,_,⟨i⟩,eq⟩
      change l ≫ f i = k ≫ h at eq
      rw [hq _ _ _ _ _ _ _ _ eq (pe ((x.data.over p g).trans hp) eq),
        y.data.natural, hq _ _ _ hp _ _ _ _ eq (pe hp eq), ← (a i).action]
      congr 1
      exact x.data.natural k p g
    preserve := by
      intro V h p hp
      apply local_ext ((J S).pullback_stable h c)
      rintro W k ⟨A,l,_,⟨i⟩,eq⟩
      change l ≫ f i = k ≫ h at eq
      rw [← Category.assoc, hq _ _ _ hp _ _ _ _ eq (pe hp eq), (a i).preserve, Category.assoc] }
  refine ⟨b, fun i => ?_⟩
  apply Map.ext
  intro V l p e
  have d : l ≫ f i = 𝟙 V ≫ l ≫ f i := (Category.id_comp _).symm
  have hp := e.trans (Category.assoc l (f i) x.along).symm
  simpa only [Category.id_comp, b, Map.pre] using hq V _ _ hp _ _ _ _ d (pe hp d)

lemma arrow_parts {x' y' : Object G X T} {a : Arrow x y} {b : Arrow x' y'}
    (hx : x = x') (hy : y = y') (e : HEq a b) : HEq a.hom b.hom ∧ HEq a.inv b.inv := by
  subst x' y'
  cases e
  exact ⟨HEq.rfl, HEq.rfl⟩

lemma glue_iso (c : Sieve.ofArrows B f ∈ J S T)
    (a : ∀ i, Arrow (pull (f i) x) (pull (f i) y))
    (compat : ∀ i j (V : Over S) (g : V ⟶ B i) (h : V ⟶ B j),
      g ≫ f i = h ≫ f j → HEq ((a i).pre g) ((a j).pre h)) :
    ∃! b : Arrow x y, ∀ i, b.pre (f i) = a i := by
  have parts i j V g h e := arrow_parts
    (by rw [pullComp, pullComp, e]) (by rw [pullComp, pullComp, e]) (compat i j V g h e)
  obtain ⟨b,hb⟩ := glue_map c (x := x) (y := y) (fun i => (a i).hom)
    (fun i j V g h e => (parts i j V g h e).1)
  obtain ⟨d,hd⟩ := glue_map c (x := y) (y := x) (fun i => (a i).inv)
    (fun i j V g h e => (parts i j V g h e).2)
  have left : b.thenMap d = .refl x := by
    apply ext_map c
    intro i
    change (b.pre (f i)).thenMap (d.pre (f i)) = _
    rw [hb,hd]; exact (a i).left
  have right : d.thenMap b = .refl y := by
    apply ext_map c
    intro i
    change (d.pre (f i)).thenMap (b.pre (f i)) = _
    rw [hd,hb]; exact (a i).right
  refine ⟨⟨b,d,left,right⟩, fun i => Arrow.ext (hb i) (hd i), ?_⟩
  intro z hz
  exact Arrow.ext (ext_map c (fun i => (congrArg Arrow.hom (hz i)).trans (hb i).symm))
    (ext_map c (fun i => (congrArg Arrow.inv (hz i)).trans (hd i).symm))

structure Transitions (f : ∀ i, B i ⟶ T) (x : ∀ i, Object G X (B i)) where
  d : ∀ i j (V : Over S) (g : V ⟶ B i) (h : V ⟶ B j), g ≫ f i = h ≫ f j →
    Arrow (pull g (x i)) (pull h (x j))
  nat : ∀ i j V g h e (W : Over S) (k : W ⟶ V),
    HEq ((d i j V g h e).pre k) (d i j W (k ≫ g) (k ≫ h) (by simp [e]))
  coc : ∀ i j k V g h l (e : g ≫ f i = h ≫ f j) (e' : h ≫ f j = l ≫ f k),
    (d i j V g h e).trans (d j k V h l e') = d i k V g l (e.trans e')

namespace Transitions
variable {x : ∀ i, Object G X (B i)} (d : Transitions f x)
  {i j n : I} {g : V ⟶ B i} {h : V ⟶ B j} {l : V ⟶ B n}

abbrev Pt (x : ∀ i, Object G X (B i)) {i : I} (g : V ⟶ B i) :=
  {p : V ⟶ (x i).data.P // p ≫ (x i).data.π = g ≫ (x i).along}

def rest (p : Pt x g) (k : W ⟶ V) : Pt x (k ≫ g) :=
  ⟨k ≫ p.val, by rw [Category.assoc,p.property,Category.assoc]⟩

def tr (g : V ⟶ B i) (h : V ⟶ B j) (e : g ≫ f i = h ≫ f j) (p : Pt x g) : Pt x h :=
  ⟨(d.d i j V g h e).hom.app (𝟙 V) p.val (by rw [Category.id_comp]; exact p.property),
    ((d.d i j V g h e).hom.over _ _ _).trans (Category.id_comp _)⟩

lemma tr_comp (e : g ≫ f i = h ≫ f j) (e' : h ≫ f j = l ≫ f n) (p : Pt x g) :
    d.tr h l e' (d.tr g h e p) = d.tr g l (e.trans e') p := by
  apply Subtype.ext
  exact congrArg (fun a : Arrow (pull g (x i)) (pull l (x n)) =>
    a.hom.app (𝟙 V) p.val (by rw [Category.id_comp]; exact p.property)) (d.coc i j n V g h l e e')

lemma tr_self (p : Pt x g) : d.tr g g rfl p = p := by
  have E := d.tr_comp (g := g) (h := g) (l := g) rfl rfl p
  let a := d.d i i V g g rfl
  have inv (q : Pt x g) :
      a.inv.app (𝟙 V) (d.tr g g rfl q).val (by rw [Category.id_comp]; exact (d.tr g g rfl q).property) = q.val :=
    congrArg (fun m : Map (pull g (x i)) (pull g (x i)) =>
      m.app (𝟙 V) q.val (by rw [Category.id_comp]; exact q.property)) a.left
  apply Subtype.ext
  rw [← inv (d.tr g g rfl p), E]
  exact inv p

lemma tr_nat (e : g ≫ f i = h ≫ f j) (p : Pt x g) (k : W ⟶ V) :
    k ≫ (d.tr g h e p).val =
      (d.tr (k ≫ g) (k ≫ h) (by simp [e]) (rest p k)).val := by
  have E := (arrow_parts (pullComp k g _) (pullComp k h _) (d.nat i j V g h e W k)).1
  have F := eval_heq (pullComp k g _) (pullComp k h _) E (𝟙 W)
    (p := k ≫ p.val) (p' := k ≫ p.val)
    (e := by simp [pull,p.property]) (e' := by simp [pull,p.property]) HEq.rfl
  simp only [tr, rest, Map.natural, Category.comp_id]
  simpa only [Arrow.pre,Map.pre,Category.id_comp] using eq_of_heq F

lemma tr_app (e : g ≫ f i = h ≫ f j) (k : W ⟶ V) (p : Pt x (k ≫ g)) :
    (d.d i j V g h e).hom.app k p.val (by rw [← Category.assoc]; exact p.property) =
    (d.tr (k ≫ g) (k ≫ h) (by simp [e]) p).val := by
  have E := (arrow_parts (pullComp k g _) (pullComp k h _) (d.nat i j V g h e W k)).1
  have F := eval_heq (pullComp k g _) (pullComp k h _) E (𝟙 W)
    (p := p.val) (p' := p.val)
    (e := by simp [pull,p.property]) (e' := by simp [pull,p.property]) HEq.rfl
  simpa only [tr, Arrow.pre, Map.pre,Category.id_comp] using eq_of_heq F

lemma tr_congr {g' : V ⟶ B i} {h' : V ⟶ B j} {e e'} {p : Pt x g} {q : Pt x g'}
    (a : g = g') (b : h = h') (c : p.val = q.val) :
    (d.tr g h e p).val = (d.tr g' h' e' q).val := by
  subst g' h'
  rw [Subtype.ext c]
end Transitions

lemma along_ext (c : Sieve.ofArrows B f ∈ J S T) (s : V ⟶ T) {a b : V ⟶ U}
    (e : ∀ (W : Over S) (k : W ⟶ V) (i : I) (g : W ⟶ B i), g ≫ f i = k ≫ s →
      k ≫ a = k ≫ b) : a = b := by
  apply local_ext ((J S).pullback_stable s c)
  rintro W k ⟨A,l,_,⟨i⟩,eq⟩
  exact e W k i l eq

lemma along_glue (c : Sieve.ofArrows B f ∈ J S T) (s : V ⟶ T)
    (a : ∀ (W : Over S) (k : W ⟶ V) (i : I) (g : W ⟶ B i), g ≫ f i = k ≫ s → (W ⟶ U))
    (compat : ∀ W k i g e (A : Over S) (l : A ⟶ W) j h e',
      l ≫ a W k i g e = a A (l ≫ k) j h e') :
    ∃ b : V ⟶ U, ∀ W k i g e, k ≫ b = a W k i g e := by
  let R := (Sieve.ofArrows B f).pullback s
  have fac (W : Over S) (k : W ⟶ V) (e : R k) : ∃ i, ∃ g : W ⟶ B i, g ≫ f i = k ≫ s := by
    obtain ⟨A,g,_,⟨i⟩,eq⟩ := e
    exact ⟨i,g,eq⟩
  choose idx r hr using fac
  obtain ⟨b,hb⟩ := glue ((J S).pullback_stable s c)
    (fun W k e => a W k _ _ (hr W k e)) (fun _ _ _ _ _ => compat ..)
  refine ⟨b, fun W k i g e => ?_⟩
  have t : R k := ⟨_,g,_,Presieve.ofArrows.mk i,e⟩
  rw [hb W k t]
  simpa only [Category.id_comp] using compat W k _ _ (hr W k t) W (𝟙 W) i g
    (by rw [Category.id_comp]; exact e)

namespace Transitions
variable {x : ∀ i, Object G X (B i)} (d : Transitions f x)
  {K : Type (u+1)} {C : K → Over S} (m : K → I) (r : ∀ a, C a ⟶ B (m a))

/-- Local coordinate maps into the glued affine scheme. -/
structure Charts where
  A : Over S
  π : A ⟶ T
  aff : IsAffineHom π.left
  smooth : Smooth π.left
  surj : Surjective π.left
  put : ∀ {V : Over S} (a : K) (k : V ⟶ C a), Pt x (k ≫ r a) → (V ⟶ A)
  over : ∀ {V} a (k : V ⟶ C a) p, put a k p ≫ π = (k ≫ r a) ≫ f (m a)
  natural : ∀ {V W} a (k : V ⟶ C a) p (l : W ⟶ V) (q : Pt x ((l ≫ k) ≫ r a)),
    l ≫ p.val = q.val → l ≫ put a k p = put a (l ≫ k) q
  compare : ∀ {V} a (k : V ⟶ C a) b (l : V ⟶ C b)
    (e : (k ≫ r a) ≫ f (m a) = (l ≫ r b) ≫ f (m b)) p q,
    put a k p = put b l q ↔ d.tr _ _ e p = q
  onto : ∀ {V} a (k : V ⟶ C a) (z : V ⟶ A), z ≫ π = (k ≫ r a) ≫ f (m a) →
    ∃ p, put a k p = z

variable {d m r} (H : Charts d m r)
  {i j : I} {g : V ⟶ B i} {h : V ⟶ B j}
  (c : Sieve.ofArrows C (fun a => r a ≫ f (m a)) ∈ J S T)

namespace Charts
def Holds (g : V ⟶ B i) (p : Pt x g) (z : V ⟶ H.A) : Prop :=
  ∀ (W : Over S) (l : W ⟶ V) a (k : W ⟶ C a)
    (e : (l ≫ g) ≫ f i = (k ≫ r a) ≫ f (m a)),
    l ≫ z = H.put a k (d.tr _ _ e (rest p l))

lemma shift (e : g ≫ f i = h ≫ f j) {p : Pt x g} {z : V ⟶ H.A} (u : H.Holds g p z) :
    H.Holds h (d.tr g h e p) z := by
  intro W l a k w
  rw [u W l a k (by simp only [Category.assoc] at w ⊢; rw [e,w])]
  have E : rest (d.tr g h e p) l =
      d.tr (l ≫ g) (l ≫ h) (by simp [e]) (rest p l) := Subtype.ext (d.tr_nat e p l)
  rw [E, tr_comp]

lemma restrict {p : Pt x g} {z : V ⟶ H.A} (u : H.Holds g p z) (l : W ⟶ V) :
    H.Holds (l ≫ g) (rest p l) (l ≫ z) := by
  intro A b a k e
  rw [← Category.assoc, u A _ a k (by rw [Category.assoc b l g]; exact e)]
  congr 1

include c in
lemma exists_put (g : V ⟶ B i) (p : Pt x g) :
    ∃! z : V ⟶ H.A, H.Holds g p z := by
  obtain ⟨z,hz⟩ := along_glue c (g ≫ f i) (fun W l a k e =>
    H.put a k (d.tr (l ≫ g) _ (by simp only [Category.assoc]; exact e.symm) (rest p l))) (by
    intro W l a k e A b t s w
    let q := d.tr (l ≫ g) (k ≫ r a) (by simp [e]) (rest p l)
    let q' := d.tr ((b ≫ l) ≫ g) ((b ≫ k) ≫ r a) (by simp [e]) (rest p (b ≫ l))
    have eq : b ≫ q.val = q'.val := by
      unfold q q'
      rw [tr_nat]
      apply tr_congr <;> simp [rest]
    rw [H.natural a k q b q' eq]
    apply (H.compare _ _ _ _ (by simp [e,w]) _ _).mpr
    exact d.tr_comp ..)
  have u : H.Holds g p z := fun W l a k e => hz W l a k (by
    simp only [Category.assoc] at e; exact e.symm)
  refine ⟨z,u,fun y v => along_ext c (g ≫ f i) ?_⟩
  intro W l a k e
  rw [v W l a k (by simp [e]), hz W l a k e]

include c in
lemma inj {p q : Pt x g} {z : V ⟶ H.A} (u : H.Holds g p z) (v : H.Holds g q z) : p = q := by
  apply Subtype.ext
  apply along_ext c (g ≫ f i)
  intro W l a k e
  have t : (l ≫ g) ≫ f i = (k ≫ r a) ≫ f (m a) := by simp [e]
  have E := (H.compare a k a k rfl _ _).mp ((u W l a k t).symm.trans (v W l a k t))
  rw [tr_self] at E
  have F := congrArg (d.tr _ _ t.symm) E
  rw [tr_comp,tr_comp,tr_self,tr_self] at F
  exact congrArg Subtype.val F

lemma holds_put (a : K) (k : V ⟶ C a) (p : Pt x (k ≫ r a)) :
    H.Holds (k ≫ r a) p (H.put a k p) := by
  intro W l b t e
  let q : Pt x ((l ≫ k) ≫ r a) := ⟨l ≫ p.val, by simp [p.property]⟩
  rw [H.natural _ _ _ _ q rfl]
  apply (H.compare _ _ _ _ (by rw [Category.assoc l k]; exact e) _ _).mpr
  apply Subtype.ext
  apply tr_congr <;> simp [q,rest]

include c in
lemma exists_get (g : V ⟶ B i) (z : V ⟶ H.A) (w : z ≫ H.π = g ≫ f i) :
    ∃! p : Pt x g, H.Holds g p z := by
  have localGet (W : Over S) (l : W ⟶ V) a (k : W ⟶ C a) (e : k ≫ r a ≫ f (m a) = l ≫ g ≫ f i) :
      ∃ p : Pt x (l ≫ g), H.Holds (l ≫ g) p (l ≫ z) := by
    obtain ⟨p,hp⟩ := H.onto a k (l ≫ z) (by simp [w,e])
    have v := H.holds_put a k p
    rw [hp] at v
    exact ⟨_,H.shift (h := l ≫ g) (by simp [e]) v⟩
  choose q hq using localGet
  obtain ⟨p,hp⟩ := along_glue c (g ≫ f i) (U := (x i).data.P)
    (fun W l a k e => (q W l a k e).val) (by
      intro W l a k e A b t s u
      have v := H.restrict (hq W l a k e) b
      have v' := hq A (b ≫ l) t s u
      rw [Category.assoc b l z] at v'
      let y : Pt x (b ≫ l ≫ g) := ⟨(q A (b ≫ l) t s u).val, by rw [(q ..).property,Category.assoc b l]⟩
      have hy : H.Holds (b ≫ l ≫ g) y (b ≫ l ≫ z) := by
        intro Z n a' k' e'
        rw [v' Z n a' k' (by rw [Category.assoc b l]; exact e')]
        congr 1
      exact congrArg Subtype.val (H.inj c v hy))
  have wp : p ≫ (x i).data.π = g ≫ (x i).along := by
    apply along_ext c (g ≫ f i)
    intro W l a k e
    rw [← Category.assoc, hp W l a k e, (q ..).property, Category.assoc]
  refine ⟨⟨p,wp⟩, ?_, fun y hy => ?_⟩
  all_goals
    try apply H.inj c hy
    intro W l a k e
    have E : k ≫ r a ≫ f (m a) = l ≫ g ≫ f i := by simpa using e.symm
    have v := H.shift e (hq W l a k E)
    have F := (H.exists_put c _ _).unique v (H.holds_put a k _)
    rw [F]
    congr 2
    exact Subtype.ext (hp W l a k E).symm

include c
lemma base_eq {p : Pt x g} {z : V ⟶ H.A} (u : H.Holds g p z) : z ≫ H.π = g ≫ f i := by
  apply along_ext c (g ≫ f i)
  intro W l a k e
  rw [← Category.assoc, u W l a k (by simp [e]), H.over, Category.assoc, e]

def encode (g : V ⟶ B i) (p : Pt x g) : V ⟶ H.A :=
  (H.exists_put c g p).choose

lemma enc (g : V ⟶ B i) (p : Pt x g) : H.Holds g p (H.encode c g p) :=
  (H.exists_put c g p).choose_spec.1

def decode (g : V ⟶ B i) (z : V ⟶ H.A) (w : z ≫ H.π = g ≫ f i) : Pt x g :=
  (H.exists_get c g z w).choose

lemma dec (g : V ⟶ B i) (z : V ⟶ H.A) (w : z ≫ H.π = g ≫ f i) :
    H.Holds g (H.decode c g z w) z := (H.exists_get c g z w).choose_spec.1

lemma unique {p : Pt x g} {z z' : V ⟶ H.A} (u : H.Holds g p z) (v : H.Holds g p z') : z = z' :=
  (H.exists_put c g p).unique u v

omit c in
def actPt (p : Pt x g) (a : V ⟶ G) : Pt x g :=
  ⟨(x i).data.act p.val a, ((x i).data.over ..).trans p.property⟩

lemma descend (z : V ⟶ H.A) (Y : Over S)
    (b : ∀ {W : Over S} {i : I} (g : W ⟶ B i), Pt x g → (W ⟶ V) → (W ⟶ Y))
    (nat : ∀ {W : Over S} {i : I} (g : W ⟶ B i) p l {A : Over S} (k : A ⟶ W),
      k ≫ b g p l = b (k ≫ g) (rest p k) (k ≫ l))
    (eq : ∀ {W : Over S} {i j : I} (g : W ⟶ B i) (h : W ⟶ B j)
      (e : g ≫ f i = h ≫ f j) p l, b g p l = b h (d.tr g h e p) l) :
    ∃ y : V ⟶ Y, ∀ {W : Over S} {i : I} (g : W ⟶ B i) (p : Pt x g)
      (l : W ⟶ V), H.Holds g p (l ≫ z) → l ≫ y = b g p l := by
  obtain ⟨y,hy⟩ := along_glue c (z ≫ H.π) (U := Y) (fun W l a k e =>
    b (k ≫ r a) (H.decode c _ (l ≫ z) (by simp [e])) l) (by
      intro W l a k e A t a' k' e'
      rw [nat, eq _ (k' ≫ r a') (by simp [e,e'])]
      congr 1
      apply H.inj c _ (H.dec c _ _ _)
      apply H.shift
      rw [Category.assoc t l z]
      exact H.restrict (H.dec c _ _ _) t)
  refine ⟨y, ?_⟩
  intro W i g p l u
  apply along_ext c (g ≫ f i)
  intro A t a k e
  have w := H.base_eq c u
  rw [← Category.assoc, hy A _ a k (by rw [Category.assoc, ← Category.assoc l, w, e]),
    nat, eq (t ≫ g) (k ≫ r a) (by simp [e])]
  congr 1
  apply H.inj c (H.dec c _ _ _)
  apply H.shift
  rw [Category.assoc]
  exact H.restrict u t

lemma action_exists (z : V ⟶ H.A) (a : V ⟶ G) :
    ∃ y : V ⟶ H.A, ∀ {W : Over S} {i : I} (g : W ⟶ B i) (p : Pt x g)
      (l : W ⟶ V), H.Holds g p (l ≫ z) → H.Holds g (actPt p (l ≫ a)) (l ≫ y) := by
  obtain ⟨y,hy⟩ := H.descend c z H.A (fun g p l => H.encode c g (actPt p (l ≫ a))) (by
    intro W i g p l A k
    apply H.unique c _ (H.enc c _ _)
    have e : actPt (rest p k) ((k ≫ l) ≫ a) = rest (actPt p (l ≫ a)) k := by
      apply Subtype.ext; simp [actPt,rest,(x i).data.natural]
    rw [e]
    exact H.restrict (H.enc c _ _) k) (by
    intro W i j g h e p l
    have t : actPt (d.tr g h e p) (l ≫ a) = d.tr g h e (actPt p (l ≫ a)) := by
      apply Subtype.ext
      exact ((d.d i j W g h e).hom.action (𝟙 W) p.val
        (by rw [Category.id_comp]; exact p.property) (l ≫ a)).symm
    apply H.unique c _ (H.enc c _ _)
    rw [t]
    exact H.shift e (H.enc c _ _))
  refine ⟨y, ?_⟩
  intro W i g p l u
  rw [hy g p l u]
  exact H.enc c _ _

def action (z : V ⟶ H.A) (a : V ⟶ G) : V ⟶ H.A := (H.action_exists c z a).choose

lemma acts {z : V ⟶ H.A} {p : Pt x g} (u : H.Holds g p z) (a : V ⟶ G) :
    H.Holds g (actPt p a) (H.action c z a) := by
  simpa only [Category.id_comp,action] using (H.action_exists c z a).choose_spec
    g p (𝟙 V) (by rw [Category.id_comp]; exact u)

lemma act_nat (z : V ⟶ H.A) (a : V ⟶ G) (l : W ⟶ V) :
    l ≫ H.action c z a = H.action c (l ≫ z) (l ≫ a) := by
  apply along_ext c ((l ≫ z) ≫ H.π)
  intro A t b k e
  have u := H.dec c (k ≫ r b) (t ≫ l ≫ z) (by simp [e])
  generalize H.decode c _ _ _ = p at u
  have v := (H.action_exists c (l ≫ z) (l ≫ a)).choose_spec _ _ t u
  rw [← Category.assoc] at u
  have w := (H.action_exists c z a).choose_spec _ _ (t ≫ l) u
  rw [Category.assoc,Category.assoc] at w
  exact H.unique c w v

lemma test (z : V ⟶ H.A) {a b : V ⟶ U}
    (e : ∀ {W : Over S} {i : I} (g : W ⟶ B i) (p : Pt x g)
      (l : W ⟶ V), H.Holds g p (l ≫ z) → l ≫ a = l ≫ b) : a = b := by
  apply along_ext c (z ≫ H.π)
  intro W l a k u
  exact e _ _ l (H.dec c (k ≫ r a) _ (by simp [u]))

def bundle : Bundle G where
  T := T
  P := H.A
  π := H.π
  act := H.action c
  over z a := by
    apply H.test c z
    intro W i g p l u
    rw [← Category.assoc, act_nat, ← Category.assoc]
    exact (H.base_eq c (H.acts c u _)).trans (H.base_eq c u).symm
  unit z := by
    apply H.test c z
    intro W i g p l u
    rw [act_nat,MonObj.comp_one]
    have E : actPt p 1 = p := Subtype.ext ((x i).data.unit _)
    have v := H.acts c u 1
    rw [E] at v
    exact H.unique c v u
  mul z a b := by
    apply H.test c z
    intro W i g p l u
    rw [act_nat,act_nat,act_nat,MonObj.comp_mul]
    have E : actPt (actPt p (l ≫ a)) (l ≫ b) = actPt p ((l ≫ a) * (l ≫ b)) :=
      Subtype.ext ((x i).data.mul ..)
    have v := H.acts c (H.acts c u (l ≫ a)) (l ≫ b)
    rw [E] at v
    exact H.unique c v (H.acts c u _)
  natural k z a := H.act_nat c z a k

lemma map_exists : ∃ b : H.A ⟶ X, ∀ {W : Over S} {i : I} (g : W ⟶ B i) (p : Pt x g)
      (l : W ⟶ H.A), H.Holds g p l → l ≫ b = p.val ≫ (x i).data.uMap := by
  obtain ⟨b,hb⟩ := H.descend c (𝟙 H.A) X (fun {_ i} _ p _ => p.val ≫ (x i).data.uMap)
    (by intros; exact (Category.assoc ..).symm)
    (by
      intro W i j g h e p l
      exact ((d.d i j W g h e).hom.preserve (𝟙 W) p.val
        (by rw [Category.id_comp]; exact p.property)).symm)
  exact ⟨b,fun g p l u => hb g p l (by rw [Category.comp_id];exact u)⟩

lemma principal : (H.bundle c).Principal := by
  have t : (H.bundle c).TrivialOn H.π := by
    refine ⟨𝟙 H.A,Category.id_comp _,?_⟩
    intro V z y e
    rw [Category.comp_id]
    apply orbitGlue _ _ _ ((J S).pullback_stable (z ≫ H.π) c)
    rintro W l ⟨A,k,_,⟨a⟩,w⟩
    change k ≫ r a ≫ f (m a) = l ≫ z ≫ H.π at w
    change y ≫ H.π = z ≫ H.π at e
    have u := H.dec c (k ≫ r a) (l ≫ z) (by simp [w])
    have v := H.dec c (k ≫ r a) (l ≫ y) (by simp [e,w])
    generalize H.decode c _ _ _ = p at u
    generalize H.decode c _ _ _ = q at v
    obtain ⟨b,hb,ub⟩ := orbit _ (x (m a)).data.principal p.val q.val
      (p.property.trans q.property.symm)
    have E : actPt p b = q := Subtype.ext hb
    refine ⟨b,H.unique c (H.acts c u b) (by rw [E];exact v),?_⟩
    intro j hj
    apply ub
    have t := H.acts c u j
    change H.action c (l ≫ z) j = l ≫ y at hj
    rw [hj] at t
    exact congrArg Subtype.val (H.inj c t v)
  have sm := H.smooth
  have su := H.surj
  have h : Sieve.ofArrows (fun _ : Unit => H.A) (fun _ => H.π) ∈ Descent.fppfTopologyOver S T := by
    rw [Descent.fppfTopologyOver, GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck (J := Scheme.fppfPrecoverage)
    rw [Presieve.ofArrows_of_unique]
    exact H.π.left.singleton_mem_fppfPrecoverage
  apply (Descent.fppfTopologyOver S).superset_covering _ h
  rintro W k ⟨A,l,_,⟨a⟩,rfl⟩
  exact Sieve.le_generate _ _ _ (trivialRefine _ t l)

def pair : Pair G X where
  toBundle := H.bundle c
  principal := H.principal c
  uMap := (H.map_exists c).choose
  equiv z a := by
    apply H.test c z
    intro W i g p l u
    change l ≫ H.action c z a ≫ _ = _
    rw [← Category.assoc,act_nat,(H.map_exists c).choose_spec _ _ _ (H.acts c u _),
      ModObj.comp_smul, GrpObj.comp_inv, ← Category.assoc l z,
      (H.map_exists c).choose_spec _ _ _ u]
    exact (x i).data.equiv .. 

def obj : Object G X T := ⟨H.pair c,𝟙 T⟩

lemma coord {z : V ⟶ H.A}
    (e : z ≫ H.π = g ≫ (pull (f i) (H.obj c)).along) : z ≫ H.π = g ≫ f i := by
  simpa [obj,pull] using e

def forward (i : I) : Map (pull (f i) (H.obj c)) (x i) where
  app g z e := (H.decode c g z (H.coord c e)).val
  over g z e := (H.decode c g z (H.coord c e)).property
  natural k g z e := congrArg Subtype.val (H.inj c
    (H.restrict (H.dec c g z (H.coord c e)) k) (H.dec c _ _ _))
  action g z e a := congrArg Subtype.val (H.inj c (H.dec c _ _ _)
    (H.acts c (H.dec c g z (H.coord c e)) a))
  preserve g z e := ((H.map_exists c).choose_spec _ _ _ (H.dec c g z (H.coord c e))).symm

def backward (i : I) : Map (x i) (pull (f i) (H.obj c)) where
  app g p e := H.encode c g ⟨p,e⟩
  over g p e := by
    change H.encode c g ⟨p,e⟩ ≫ H.π = g ≫ f i ≫ 𝟙 T
    rw [Category.comp_id]
    exact H.base_eq c (H.enc c _ _)
  natural k g p e := H.unique c (H.restrict (H.enc c g ⟨p,e⟩) k) (H.enc c _ _)
  action g p e a := H.unique c (H.enc c _ _) (H.acts c (H.enc c g ⟨p,e⟩) a)
  preserve g p e := (H.map_exists c).choose_spec _ _ _ (H.enc c g ⟨p,e⟩)

def chart (i : I) : Arrow (pull (f i) (H.obj c)) (x i) where
  hom := H.forward c i
  inv := H.backward c i
  left := by
    apply Map.ext
    intro V g z e
    exact H.unique c (H.enc c _ _) (H.dec c g z (H.coord c e))
  right := by
    apply Map.ext
    intro V g p e
    exact congrArg Subtype.val (H.inj c (H.dec c _ _ _) (H.enc c g ⟨p,e⟩))

omit c in
lemma arrow_heq {a b b' : Object G X V} (e : b = b') {u : Arrow b a} {v : Arrow b' a}
    (h : ∀ {W} (k : W ⟶ V) p q e e', HEq p q → HEq (u.hom.app k p e) (v.hom.app k q e')) :
    HEq u v := by
  subst b'
  have eq : u.hom = v.hom := Map.ext fun k p e => eq_of_heq (h k p p e e HEq.rfl)
  apply heq_of_eq
  apply Arrow.ext eq
  calc
    u.inv = u.inv.thenMap (Map.refl _) := rfl
    _ = u.inv.thenMap (v.hom.thenMap v.inv) := by rw [v.left]
    _ = (u.inv.thenMap u.hom).thenMap v.inv := by rw [eq]; rfl
    _ = v.inv := by rw [u.right];rfl

lemma compatible (e : g ≫ f i = h ≫ f j) :
    HEq (((H.chart c i).pre g).trans (d.d i j V g h e)) ((H.chart c j).pre h) := by
  apply arrow_heq (by rw [pullComp,pullComp,e])
  intro W k p q u v he
  have eq : p = q := eq_of_heq he
  subst q
  have u' : p ≫ H.π = (k ≫ g) ≫ f i := by simpa [obj,pull,pair,bundle] using u
  have v' : p ≫ H.π = (k ≫ h) ≫ f j := by simpa [obj,pull,pair,bundle] using v
  apply heq_of_eq
  exact (d.tr_app e k (H.decode c _ p u')).trans (congrArg Subtype.val
    (H.inj c (H.shift _ (H.dec c _ _ u')) (H.dec c _ _ v')))
end Charts

open Specs.GeoVolumeTwo.RelSpec
variable (d : Transitions f x) (m : K → I) (r : ∀ a, C a ⟶ B (m a))

abbrev Y (x : ∀ i, Object G X (B i)) (a : K) := (pull (r a) (x (m a))).realizedBundle.P
abbrev baseY (x : ∀ i, Object G X (B i)) (a : K) : Y m r x a ⟶ C a :=
  (pull (r a) (x (m a))).base
abbrev projY (x : ∀ i, Object G X (B i)) (a : K) : Y m r x a ⟶ (x (m a)).data.P :=
  (pull (r a) (x (m a))).proj
abbrev cover (f : ∀ i, B i ⟶ T) (a : K) := r a ≫ f (m a)

variable {m r} {a b t : K}
def coordY (p : V ⟶ Y m r x a) : Pt x ((p ≫ baseY m r x a) ≫ r a) :=
  ⟨p ≫ projY m r x a, ((pull (r a) (x (m a))).squareAt p).trans (Category.assoc ..).symm⟩
def liftY (k : V ⟶ C a) (p : Pt x (k ≫ r a)) : V ⟶ Y m r x a :=
  pullback.lift k p.val (by rw [p.property,Category.assoc])

def Rel (p : V ⟶ Y m r x a) (q : V ⟶ Y m r x b) : Prop :=
  ∃ e : ((p ≫ baseY m r x a) ≫ r a) ≫ f (m a) = ((q ≫ baseY m r x b) ≫ r b) ≫ f (m b),
    d.tr _ _ e (coordY p) = coordY q

lemma rel_base {p : V ⟶ Y m r x a} {q : V ⟶ Y m r x b} (u : d.Rel p q) :
    p ≫ baseY m r x a ≫ cover m r f a = q ≫ baseY m r x b ≫ cover m r f b := by
  simpa only [Category.assoc,cover] using u.choose

lemma rel_nat {p : V ⟶ Y m r x a} {q : V ⟶ Y m r x b} (u : d.Rel p q) (l : W ⟶ V) :
    d.Rel (l ≫ p) (l ≫ q) := by
  obtain ⟨e,v⟩ := u
  refine ⟨by simp only [Category.assoc] at e ⊢;rw [e],Subtype.ext ?_⟩
  have E := d.tr_nat e (coordY p) l
  rw [v] at E
  refine Eq.trans (d.tr_congr ?_ ?_ ?_) (E.symm.trans ?_) <;> simp [coordY,rest]

lemma rel_lift (p : V ⟶ Y m r x a) (k : V ⟶ C b)
    (e : p ≫ baseY m r x a ≫ cover m r f a = k ≫ cover m r f b) :
    ∃! q : V ⟶ Y m r x b, q ≫ baseY m r x b = k ∧ d.Rel p q := by
  have E : ((p ≫ baseY m r x a) ≫ r a) ≫ f (m a) = (k ≫ r b) ≫ f (m b) := by
    simpa only [cover,Category.assoc] using e
  let y := d.tr _ _ E (coordY p)
  let q : V ⟶ Y m r x b := liftY k y
  have hq : q ≫ baseY m r x b = k := pullback.lift_fst ..
  have uq : q ≫ projY m r x b = y.val := pullback.lift_snd ..
  refine ⟨q,⟨hq,by
    refine ⟨by rw [hq]; exact E,Subtype.ext ?_⟩
    exact (d.tr_congr rfl (by rw [hq]) rfl).trans uq.symm⟩,?_⟩
  rintro w ⟨hw,e',t⟩
  apply pullback.hom_ext
  · exact hw.trans hq.symm
  · exact (congrArg Subtype.val t).symm.trans
      ((d.tr_congr rfl (by rw [hw]) rfl).trans uq.symm)

def Raw {Z : Scheme.{u}} (p : Z ⟶ (Y m r x a).left) (q : Z ⟶ (Y m r x b).left) : Prop :=
  ∃ (s : Z ⟶ S) (p' : Over.mk s ⟶ Y m r x a) (q' : Over.mk s ⟶ Y m r x b),
    p'.left = p ∧ q'.left = q ∧ d.Rel p' q'

lemma raw_iff (p : V ⟶ Y m r x a) (q : V ⟶ Y m r x b) :
    d.Raw (m := m) (r := r) (a := a) (b := b) p.left q.left ↔ d.Rel p q := by
  refine ⟨?_, fun u => ⟨V.hom,p,q,rfl,rfl,u⟩⟩
  rintro ⟨s,p',q',ep,eq,u⟩
  have es : s = V.hom := (Over.w p').symm.trans (by rw [ep,Over.w])
  subst s
  have P : p' = p := Over.OverMorphism.ext ep
  have Q : q' = q := Over.OverMorphism.ext eq
  subst p' q'
  exact u

variable [Smooth G.hom] [IsAffineHom G.hom]
variable (m r)
def affines (x : ∀ i, Object G X (B i)) (a : K) : Aff (C a).left :=
  ⟨Over.mk (baseY m r x a).left,
    (geometry _ (pull (r a) (x (m a))).realizedPrincipal).1⟩

def datum : DES02.Datum (fun a => (cover m r f a).left) (affines m r x) where
  rel := fun {_ a b} p q => d.Raw (m := m) (r := r) (a := a) (b := b) p q
  base := by
    rintro Z a b _ _ ⟨s,p,q,rfl,rfl,u⟩
    exact congrArg (fun t => t.left) (d.rel_base u)
  natural := by
    rintro Z W a b _ _ ⟨s,p,q,rfl,rfl,u⟩ k
    let l : Over.mk (k ≫ s) ⟶ Over.mk s := Over.homMk k
    exact ⟨_,l ≫ p,l ≫ q,rfl,rfl,d.rel_nat u l⟩
  symm := by
    rintro Z a b _ _ ⟨s,p,q,rfl,rfl,e,v⟩
    refine ⟨s,q,p,rfl,rfl,e.symm,?_⟩
    rw [← v,tr_comp,tr_self]
  trans := by
    rintro Z a b t _ _ z ⟨s,p,q,rfl,rfl,e,v⟩ h
    obtain ⟨s',q',w,eq,rfl,e',v'⟩ := h
    have es : s' = s := (Over.w q').symm.trans (by rw [eq,Over.w];rfl)
    subst s'
    have E : q' = q := Over.OverMorphism.ext eq
    subst q'
    refine ⟨s,p,w,rfl,rfl,e.trans e',?_⟩
    rw [← d.tr_comp e e',v,v']
  lift := by
    intro Z a b p k e
    let V := Over.mk (k ≫ (C b).hom)
    let l : V ⟶ C b := Over.homMk k
    let y : V ⟶ Y m r x a := Over.homMk p (by
      change p ≫ (Y m r x a).hom = k ≫ (C b).hom
      change p ≫ (baseY m r x a).left ≫ (cover m r f a).left =
        k ≫ (cover m r f b).left at e
      rw [← Over.w (baseY m r x a), ← Over.w (cover m r f a),
        ← Over.w (cover m r f b)]
      simpa only [Category.assoc] using congrArg (fun t => t ≫ T.hom) e)
    obtain ⟨q,⟨w,u⟩,uniq⟩ := d.rel_lift y l (Over.OverMorphism.ext e)
    refine ⟨q.left,⟨congrArg (fun t => t.left) w, (d.raw_iff y q).mpr u⟩,?_⟩
    rintro q' ⟨w',v⟩
    let z : V ⟶ Y m r x b := Over.homMk q' (by
      change q' ≫ (Y m r x b).hom = k ≫ (C b).hom
      rw [← Over.w (baseY m r x b), ← Category.assoc]
      exact congrArg (fun t => t ≫ (C b).hom) w')
    exact congrArg (fun t => t.left) (uniq z ⟨Over.OverMorphism.ext w',(d.raw_iff y z).mp v⟩)

lemma chart_exists (hc : Presieve.ofArrows _ (fun a => (cover m r f a).left) ∈
    Scheme.fpqcPrecoverage T.left) : Nonempty (Charts d m r) := by
  obtain ⟨A,⟨Q⟩⟩ := (DES02.effective.2.2.2.2.2 _ hc).2.1 _ (d.datum m r)
  let Z := Over.mk (A.obj.hom ≫ T.hom)
  let π : Z ⟶ T := Over.homMk A.obj.hom
  have sq (a : K) : IsPullback (Q.p a) (baseY m r x a).left π.left (cover m r f a).left :=
    Q.square a
  let u (a : K) : Y m r x a ⟶ Z := Over.homMk (Q.p a) (by
    change Q.p a ≫ π.left ≫ T.hom = _
    rw [← Category.assoc,(sq a).w,Category.assoc,Over.w,Over.w])
  have eq (a : K) : u a ≫ π = baseY m r x a ≫ cover m r f a :=
    Over.OverMorphism.ext (sq a).w
  have loc (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (a : K)
      (h : P (baseY m r x a).left) : P (pullback.snd π.left (cover m r f a).left) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := P) (sq a).isoPullback.hom,
      (sq a).isoPullback_hom_snd]
    exact h
  have geo (a : K) := geometry _ (pull (r a) (x (m a))).realizedPrincipal
  refine ⟨⟨Z,π,A.property,
    DesFlatLocal.of_single_descent _ hc (@Smooth) _ (fun a => loc _ a (geo a).2.1),
    DesFlatLocal.of_single_descent _ hc (@Surjective) _ (fun a => loc _ a (geo a).2.2.1),
    fun {_} a k p => liftY k p ≫ u a, ?_, ?_, ?_, ?_⟩⟩
  · intro V a k p
    rw [Category.assoc,eq,← Category.assoc,show liftY k p ≫ baseY m r x a = k from
      pullback.lift_fst ..,Category.assoc]
  · intro V W a k p l q e
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [liftY,e]
  · intro V a k b l e p q
    have E : liftY k p ≫ u a = liftY l q ≫ u b ↔ d.Rel (liftY k p) (liftY l q) := by
      rw [← d.raw_iff]
      have w := Q.exactRel (i := a) (j := b) (liftY k p).left (liftY l q).left
      exact ⟨fun t => w.mpr (congrArg (fun z => z.left) t),fun t => Over.OverMorphism.ext (w.mp t)⟩
    rw [E]
    have s : liftY k p ≫ baseY m r x a = k := pullback.lift_fst ..
    have t : liftY l q ≫ baseY m r x b = l := pullback.lift_fst ..
    have v : (coordY (liftY k p)).val = p.val := pullback.lift_snd ..
    have w : (coordY (liftY l q)).val = q.val := pullback.lift_snd ..
    constructor
    · rintro ⟨eq',h⟩
      apply Subtype.ext
      exact (d.tr_congr (by rw [s]) (by rw [t]) v.symm).trans
        ((congrArg Subtype.val h).trans w)
    · intro h
      refine ⟨by rw [s,t];exact e,Subtype.ext ?_⟩
      exact (d.tr_congr (by rw [s]) (by rw [t]) v).trans
        ((congrArg Subtype.val h).trans w.symm)
  · intro V a k z e
    have w : z.left ≫ π.left = k.left ≫ (cover m r f a).left := by
      rw [Category.assoc k] at e
      exact congrArg (fun t => t.left) e
    let p : V ⟶ Y m r x a := Over.homMk ((sq a).lift _ _ w) (by
      rw [← Over.w (baseY m r x a),← Category.assoc,(sq a).lift_snd,Over.w])
    have s : p ≫ baseY m r x a = k := Over.OverMorphism.ext ((sq a).lift_snd ..)
    let q : Pt x (k ≫ r a) := ⟨(coordY p).val,by rw [← s];exact (coordY p).property⟩
    have h : liftY k q = p := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans s.symm
      · exact pullback.lift_snd ..
    refine ⟨q,?_⟩
    rw [h]
    exact Over.OverMorphism.ext ((sq a).lift_fst ..)

lemma effective (hc : Sieve.ofArrows B f ∈ J S T) :
    ∃ (z : Object G X T) (a : ∀ i, Arrow (pull (f i) z) (x i)),
      ∀ i j V g h e, HEq (((a i).pre g).trans (d.d i j V g h e)) ((a j).pre h) := by
  obtain ⟨L,U,p,hp,fac⟩ := refineCover hc
  have lift (a : L) : ∃ i, ∃ k : U a ⟶ B i, k ≫ f i = p a := by
    obtain ⟨A,k,_,⟨i⟩,eq⟩ := fac a
    exact ⟨i,k,eq⟩
  choose m r hr using lift
  have E : cover m r f = p := funext hr
  rw [← E] at hp
  have c : Sieve.ofArrows U (cover m r f) ∈ J S T := by
    rw [J, Descent.fpqcTopologyOver, GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
    exact Precoverage.generate_mem_toGrothendieck hp
  obtain ⟨H⟩ := d.chart_exists m r hp
  exact ⟨H.obj c,H.chart c,fun _ _ _ _ _ e => H.compatible c e⟩

end Transitions

theorem descent : Specs.GeoVolumeTwo.DesTorsors.descent.{u} := by
  intro S G X grp act sm aff sep
  have stack (L : GrothendieckTopology (Over S))
      (le : ∀ {T : Over S} {R : Sieve T}, R ∈ L T → R ∈ J S T) :
      (quotientSystem G X).StackFor L := by
    intro T I B f hf
    have c := le hf
    constructor
    · intro x y a compat
      exact glue_iso c (x := x) (y := y) a compat
    · intro x d nat coc
      let D : Transitions (G := G) (X := X) f x := ⟨d,nat,coc⟩
      exact D.effective c
  exact ⟨stack _ (fun h => h), stack _ (fun h => fppf_le h)⟩

end GeoVolumeTwo.DesTorsors
