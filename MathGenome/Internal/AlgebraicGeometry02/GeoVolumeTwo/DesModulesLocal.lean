import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesModulesLocal

open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Limits
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u t v w z
noncomputable section
namespace GeoVolumeTwo.DesModulesLocal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Solves {ι : Type t} {S Y : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S} (D : modules.DescentData f) (g : Y ⟶ S) := Solution D g

variable {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{w,z}}
  {ι : Type t} {S Y X Z W V : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S}
set_option quotPrecheck false
local notation "pb " a:arg => (F.map (Quiver.Hom.op a).toLoc).toFunctor

variable {M : F.obj (.mk (op X))} {N : F.obj (.mk (op Y))} {L : F.obj (.mk (op S))}
  {a : Z ⟶ X} {b : Z ⟶ Y} {c : Z ⟶ S}

def iter (M : F.obj (.mk (op X))) (p : Y ⟶ X) (k : Z ⟶ Y) (q : Z ⟶ X) (h : k ≫ p = q) :
    (pb q).obj M ≅ (pb k).obj ((pb p).obj M) :=
  (Cat.Hom.toNatIso (F.mapComp' p.op.toLoc k.op.toLoc q.op.toLoc (by grind))).app M

lemma iter_nat (M : F.obj (.mk (op X))) (p : Y ⟶ X) (k : Z ⟶ Y) (q : Z ⟶ X) (h : k ≫ p = q)
    (d : W ⟶ Z) (r : W ⟶ X) (l : W ⟶ Y) (hr : d ≫ q = r) (hl : d ≫ k = l) :
    pullHom (iter M p k q h).hom d r l hr hl =
      (iter M p l r (by rw [← hl, ← hr, Category.assoc,h])).hom := by
  dsimp [pullHom, iter, Cat.Hom.toNatIso]
  rw [F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc p.op.toLoc k.op.toLoc
    d.op.toLoc q.op.toLoc l.op.toLoc r.op.toLoc (by grind) (by grind) (by grind)]
  simp [← Cat.Hom₂.comp_app]

lemma pull_comp (x : (pb a).obj M ⟶ (pb b).obj N) (y : (pb b).obj N ⟶ (pb c).obj L)
    (d : W ⟶ Z) (r : W ⟶ X) (s : W ⟶ Y) (t : W ⟶ S)
    (hr : d ≫ a = r) (hs : d ≫ b = s) (ht : d ≫ c = t) :
    pullHom (x ≫ y) d r t hr ht =
    pullHom x d r s hr hs ≫ pullHom y d s t hs ht := by
  simp [pullHom, ← reassoc_of% Cat.Hom₂.comp_app]

lemma pull_inv (x : (pb a).obj M ≅ (pb b).obj N)
    (d : W ⟶ Z) (r : W ⟶ X) (s : W ⟶ Y)
    (hr : d ≫ a = r) (hs : d ≫ b = s)
    (y : (pb r).obj M ≅ (pb s).obj N)
    (h : pullHom x.hom d r s hr hs = y.hom) :
    pullHom x.inv d s r hs hr = y.inv := by
  rw [← cancel_epi y.hom, Iso.hom_inv_id, ← h, ← pull_comp x.hom x.inv d r s r hr hs hr]
  simp [pullHom, ← Cat.Hom₂.comp_app]

lemma pull_map {M' : F.obj (.mk (op X))} (φ : M ⟶ M') (a : Z ⟶ X) (k : W ⟶ Z)
    (r : W ⟶ X) (h : k ≫ a = r) :
    pullHom ((pb a).map φ) k r r h h = (pb r).map φ := by
  simp [pullHom]

def factorComp (D : F.DescentData f) (i : ι) (p : Y ⟶ T i) :
    Comparison D (p ≫ f i) ((pb p).obj (D.obj i)) where
  e Z a j b h := (iter _ p a (a ≫ p) rfl).symm ≪≫
    D.iso (a ≫ p ≫ f i) (a ≫ p) b (Category.assoc ..) h
  nat Z W a j b h k a' b' ha hb := by
    have hp : k ≫ a ≫ p = a' ≫ p := by rw [← Category.assoc,ha]
    simp only [Iso.trans_hom, Iso.symm_hom, Pseudofunctor.DescentData.iso_hom]
    rw [pull_comp _ _ k a' (a' ≫ p) b' ha hp hb,
      pull_inv _ _ _ _ hp ha _ (iter_nat _ p a _ rfl k _ _ hp ha),
      D.pullHom_hom k _ (a' ≫ p ≫ f i) (by rw [← Category.assoc, ha]) _ _ (Category.assoc ..) h _ _ hp hb]
  compat Z a j l b c h hc := by
    simp only [Iso.trans_hom, Pseudofunctor.DescentData.iso_hom]
    rw [Category.assoc, D.hom_comp]

theorem factor : Specs.GeoVolumeTwo.DesModulesLocal.factor.{u,t} := by
  intro H ι S Y T f D hd g i a h
  subst g
  exact ⟨_, H a (hd i), ⟨factorComp D i a⟩⟩

def expand {p : Y ⟶ X} (e : (pb p).obj M ≅ N) (k : Z ⟶ Y) (q : Z ⟶ X) (h : k ≫ p = q) :
    (pb q).obj M ≅ (pb k).obj N := iter M p k q h ≪≫ (pb k).mapIso e

lemma expand_nat {p : Y ⟶ X} (e : (pb p).obj M ≅ N) (k : Z ⟶ Y) (q : Z ⟶ X) (h : k ≫ p = q)
    (d : W ⟶ Z) (r : W ⟶ X) (l : W ⟶ Y) (hr : d ≫ q = r) (hl : d ≫ k = l) :
    pullHom (expand e k q h).hom d r l hr hl =
      (expand e l r (by rw [← hl, ← hr, Category.assoc,h])).hom := by
  simp only [expand, Iso.trans_hom, Functor.mapIso_hom]
  rw [pull_comp _ _ d r l l hr hl hl, iter_nat, pull_map]

def unitIso (N : F.obj (.mk (op Y))) : (pb (𝟙 Y)).obj N ≅ N :=
  (Cat.Hom.toNatIso (F.mapId (.mk (op Y)))).app N

lemma expand_unit {p : Y ⟶ X} (e : (pb p).obj M ≅ (pb (𝟙 Y)).obj N)
    (k : Z ⟶ Y) (q : Z ⟶ X) (h : k ≫ p = q) :
    (expand (e ≪≫ unitIso N) k q h).hom =
      pullHom e.hom k q k h (Category.comp_id _) := by
  dsimp [expand, iter, unitIso, Cat.Hom.toNatIso, pullHom]
  simp [F.mapComp'_id_comp_inv_app]

lemma ofObj_hom (f : ∀ i, T i ⟶ S) (L : F.obj (.mk (op S))) (q : Y ⟶ S) {i j : ι}
    (a : Y ⟶ T i) (b : Y ⟶ T j) (h : a ≫ f i = q) (l : b ≫ f j = q) :
    ((F.toDescentData f).obj L).hom q a b h l =
    (iter L (f i) a q h).inv ≫ (iter L (f j) b q l).hom := rfl

def globalIso {D : F.DescentData f} (C : Comparison D (𝟙 S) L) :
    (F.toDescentData f).obj L ≅ D := by
  let e (i : ι) := C.e (f i) (𝟙 (T i)) (by simp) ≪≫ unitIso (D.obj i)
  have he (Z : Scheme.{u}) (a : Z ⟶ S) (i : ι) (b : Z ⟶ T i) (h : b ≫ f i = a) :
      (expand (e i) b a h).hom = (C.e a b (by simp [h])).hom := by
    unfold e
    rw [expand_unit, C.nat]
  refine Pseudofunctor.DescentData.isoMk (fun i => e i) ?_
  intro Z q i j a b ha hb
  have h := C.compat q a b (by simp [ha]) (by simp [hb])
  rw [← he Z q i a ha, ← he Z q j b hb] at h
  simp only [Category.comp_id, expand, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h
  rw [ofObj_hom, ← cancel_epi (iter L (f i) a q ha).hom, Category.assoc (iter L (f i) a q ha).inv, Iso.hom_inv_id_assoc]
  exact h

theorem finish : Specs.GeoVolumeTwo.DesModulesLocal.finish.{u,t} := by
  rintro ι S T f D ⟨M,hM,⟨C⟩⟩
  exact ⟨M,hM,⟨globalIso C⟩⟩

variable (P : ∀ {X : Scheme.{u}}, F.obj (.mk (op X)) → Prop)

def Stable : Prop := ∀ {X Y : Scheme.{u}} (p : Y ⟶ X) {M : F.obj (.mk (op X))},
  P M → P ((pb p).obj M)

def FullOn : Prop := ∀ {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S),
  Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S →
  ∀ {M N : F.obj (.mk (op S))}, P M → P N →
    Function.Bijective (fun a : M ⟶ N => (F.toDescentData f).map a)

variable {P}

lemma bc {q : Z ⟶ S} (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S) :
    Presieve.ofArrows (fun i => pullback (f i) q) (fun i => pullback.snd (f i) q) ∈
      Descent.fpqcPrecoverage Z := by
  rw [Presieve.ofArrows_pullback]
  exact Precoverage.pullbackArrows_mem q hf

lemma local_ext (hp : Stable P) (ff : FullOn.{u,t,w,z} P)
    (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S)
    (hm : P M) (hn : P N) (q : Z ⟶ S)
    {x y : (pb a).obj M ⟶ (pb b).obj N}
    (h : ∀ (W : Scheme.{u}) (d : W ⟶ Z) (i : ι) (c : W ⟶ T i), c ≫ f i = d ≫ q →
      pullHom x d (d ≫ a) (d ≫ b) rfl rfl = pullHom y d (d ≫ a) (d ≫ b) rfl rfl) : x = y := by
  apply (ff _ (bc (q := q) hf) (hp a hm) (hp b hn)).1
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  let d := pullback.snd (f i) q
  change (pb d).map x = (pb d).map y
  rw [map_eq_pullHom x d _ _ rfl rfl, map_eq_pullHom y d _ _ rfl rfl,
    h _ d i (pullback.fst _ _) pullback.condition]

lemma lift_iso (ff : FullOn.{u,t,w,z} P)
    (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S)
    {A B : F.obj (.mk (op S))} (ha : P A) (hb : P B)
    (e : (F.toDescentData f).obj A ≅ (F.toDescentData f).obj B) :
    ∃ E : A ≅ B, (F.toDescentData f).map E.hom = e.hom := by
  obtain ⟨x,hx⟩ := (ff _ hf ha hb).2 e.hom
  obtain ⟨y,hy⟩ := (ff _ hf hb ha).2 e.inv
  exact ⟨⟨x,y,(ff _ hf ha ha).1 (by simp [hx,hy]), (ff _ hf hb hb).1 (by simp [hx,hy])⟩,hx⟩

def conjugate (M : F.obj (.mk (op X))) (N : F.obj (.mk (op Y)))
    (a : Z ⟶ X) (b : Z ⟶ Y) (d : W ⟶ Z)
    (x : (pb (d ≫ a)).obj M ≅ (pb (d ≫ b)).obj N) :
    (pb d).obj ((pb a).obj M) ≅ (pb d).obj ((pb b).obj N) :=
  (iter _ a d _ rfl).symm ≪≫ x ≪≫ iter _ b d _ rfl

lemma conjugate_nat
    (k : W ⟶ Z) (l : V ⟶ W) (r : V ⟶ Z) (h : l ≫ k = r)
    (y : (pb (k ≫ a)).obj M ≅ (pb (k ≫ b)).obj N) :
    pullHom (conjugate M N a b k y).hom l r r h h =
    (iter M a r _ rfl).inv ≫ pullHom y.hom l (r ≫ a) (r ≫ b)
      (by rw [← Category.assoc,h]) (by rw [← Category.assoc,h]) ≫ (iter N b r _ rfl).hom := by
  have ha : l ≫ k ≫ a = r ≫ a := by rw [← Category.assoc,h]
  have hb : l ≫ k ≫ b = r ≫ b := by rw [← Category.assoc,h]
  simp only [conjugate, Iso.trans_hom, Iso.symm_hom]
  rw [pull_comp _ _ l r (r ≫ a) r h ha h, pull_comp _ _ l _ (r ≫ b) _ ha hb h,
      pull_inv _ _ _ _ ha h _ (iter_nat M a k _ rfl l _ _ ha h), iter_nat]

/-- Isomorphisms on tests lifting to a member of f, independent of the lift. -/
structure Rule (M : F.obj (.mk (op X))) (N : F.obj (.mk (op Y)))
    (a : Z ⟶ X) (b : Z ⟶ Y) (f : ∀ i, T i ⟶ S) (q : Z ⟶ S) where
  e ⦃W : Scheme.{u}⦄ (d : W ⟶ Z) (r : W ⟶ X) (s : W ⟶ Y)
    (hr : d ≫ a = r) (hs : d ≫ b = s) ⦃i : ι⦄ (c : W ⟶ T i) (hc : c ≫ f i = d ≫ q) :
    (pb r).obj M ≅ (pb s).obj N
  nat ⦃W V : Scheme.{u}⦄ (d : W ⟶ Z) (r : W ⟶ X) (s : W ⟶ Y)
    (hr : d ≫ a = r) (hs : d ≫ b = s) ⦃i : ι⦄ (c : W ⟶ T i) (hc : c ≫ f i = d ≫ q)
    (k : V ⟶ W) (d' : V ⟶ Z) (r' : V ⟶ X) (s' : V ⟶ Y)
    (hd : k ≫ d = d') (hr' : k ≫ r = r') (hs' : k ≫ s = s')
    ⦃j : ι⦄ (c' : V ⟶ T j) (hc' : c' ≫ f j = d' ≫ q) :
    pullHom (e d r s hr hs c hc).hom k r' s' hr' hs' =
      (e d' r' s' (by rw [← hd,← hr',← hr,Category.assoc])
        (by rw [← hd,← hs',← hs,Category.assoc]) c' hc').hom

variable {q : Z ⟶ S}

lemma comm_iff {A B : F.obj (.mk (op S))} (x : ∀ i, (pb (f i)).obj A ≅ (pb (f i)).obj B)
    (q : Z ⟶ S) {i j : ι} (k : Z ⟶ T i) (l : Z ⟶ T j) (hk : k ≫ f i = q) (hl : l ≫ f j = q)
    (h : pullHom (x i).hom k q q hk hk = pullHom (x j).hom l q q hl hl) :
    (pb k).map (x i).hom ≫ ((F.toDescentData f).obj B).hom q k l hk hl =
      ((F.toDescentData f).obj A).hom q k l hk hl ≫ (pb l).map (x j).hom := by
  rw [ofObj_hom, ofObj_hom, map_eq_pullHom (x i).hom k q q hk hk,
    map_eq_pullHom (x j).hom l q q hl hl, h]
  dsimp [iter, Cat.Hom.toNatIso]
  simp [← reassoc_of% Cat.Hom₂.comp_app]

lemma glue_rule (hp : Stable P) (ff : FullOn.{u,t,w,z} P)
    (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S)
    (hm : P M) (hn : P N) (R : Rule M N a b f q) :
    ∃ E : (pb a).obj M ≅ (pb b).obj N,
      ∀ (W : Scheme.{u}) (d : W ⟶ Z) (r : W ⟶ X) (s : W ⟶ Y)
        (hr : d ≫ a = r) (hs : d ≫ b = s) (i : ι) (c : W ⟶ T i) (hc : c ≫ f i = d ≫ q),
      pullHom E.hom d r s hr hs = (R.e d r s hr hs c hc).hom := by
  let p (i : ι) := pullback.snd (f i) q
  let u (i : ι) := pullback.fst (f i) q
  let x (i : ι) := R.e (p i) _ _ rfl rfl (u i) pullback.condition
  let y (i : ι) := conjugate M N a b (p i) (x i)
  let e : (F.toDescentData p).obj ((pb a).obj M) ≅
      (F.toDescentData p).obj ((pb b).obj N) := by
    refine Pseudofunctor.DescentData.isoMk (fun i => y i) ?_
    intro V r i j k l hk hl
    apply comm_iff (f := p) y r k l hk hl
    have h : (k ≫ u i) ≫ f i = r ≫ q := by
      rw [Category.assoc, show u i ≫ f i = p i ≫ q from pullback.condition, ← Category.assoc,hk]
    unfold y x
    rw [conjugate_nat, conjugate_nat,
      R.nat _ _ _ _ _ _ _ k r _ _ hk _ _ (k ≫ u i) h,
      R.nat _ _ _ _ _ _ _ l r _ _ hl _ _ (k ≫ u i) h]
  obtain ⟨E,hE⟩ := lift_iso ff (bc (q := q) hf) (hp a hm) (hp b hn) e
  have hh (i : ι) : pullHom E.hom (p i) _ _ rfl rfl = (x i).hom := by
    have h : (pb (p i)).map E.hom = (y i).hom :=
      congrArg (fun z => Pseudofunctor.DescentData.Hom.hom z i) hE
    unfold pullHom
    rw [h]
    dsimp [y, conjugate, iter, Cat.Hom.toNatIso]
    simp [← reassoc_of% Cat.Hom₂.comp_app, ← Cat.Hom₂.comp_app]
  refine ⟨E,?_⟩
  intro W d r s hr hs i c hc
  let k := pullback.lift c d hc
  have hk : k ≫ p i = d := pullback.lift_snd ..
  have h := R.nat (p i) _ _ rfl rfl (u i) pullback.condition k d r s hk
    (by rw [← Category.assoc,hk,hr]) (by rw [← Category.assoc,hk,hs]) c hc
  change pullHom (x i).hom _ _ _ _ _ = _ at h
  rw [← hh, pullHom_pullHom] at h
  simp only [hk] at h
  exact h

variable {D : F.DescentData f} {g : X ⟶ S} {g' : Y ⟶ S}

lemma independent (C : Comparison D g M) (B : Comparison D g' N)
    (a : Z ⟶ X) (b : Z ⟶ Y) {i j : ι} (c : Z ⟶ T i) (d : Z ⟶ T j)
    (hc : c ≫ f i = a ≫ g) (hd : d ≫ f j = a ≫ g)
    (lc : c ≫ f i = b ≫ g') (ld : d ≫ f j = b ≫ g') :
    (C.e a c hc).hom ≫ (B.e b c lc).inv = (C.e a d hd).hom ≫ (B.e b d ld).inv := by
  have he := hc.symm.trans lc
  have h : D.hom (a ≫ g) c d hc hd = D.hom (b ≫ g') c d lc ld := by
    generalize a ≫ g = x at *; generalize b ≫ g' = y at *; subst he; rfl
  rw [← cancel_mono (B.e b d ld).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← B.compat b c d lc ld, Iso.inv_hom_id_assoc, ← h, C.compat]

lemma triangle {g : X ⟶ S} {q : Z ⟶ S} {a : Z ⟶ X}
    (h : a ≫ g = q) {d : W ⟶ Z} {r : W ⟶ X} (hr : d ≫ a = r) :
    r ≫ g = d ≫ q := by rw [← hr,Category.assoc,h]

def pairRule (C : Comparison D g M) (B : Comparison D g' N)
    (a : Z ⟶ X) (b : Z ⟶ Y) (q : Z ⟶ S) (ha : a ≫ g = q) (hb : b ≫ g' = q) :
    Rule M N a b f q where
  e W d r s hr hs i c hc :=
    C.e r c (hc.trans (triangle ha hr).symm) ≪≫ (B.e s c (hc.trans (triangle hb hs).symm)).symm
  nat W V d r s hr hs i c hc k d' r' s' hd hr' hs' j c' hc' := by
    simp only [Iso.trans_hom,Iso.symm_hom]
    rw [pull_comp _ _ k r' (k ≫ c) s' hr' rfl hs', C.nat,
      pull_inv _ _ _ _ hs' rfl _ (B.nat _ _ _ k s' (k ≫ c) hs' rfl)]
    apply independent

variable {κ : Type v} {U : κ → Scheme.{u}} {p : ∀ j, U j ⟶ Y}

structure Agreement (D : F.DescentData f) (g : Y ⟶ S) (E : F.DescentData p) where
  C (j : κ) : Comparison D (p j ≫ g) (E.obj j)
  eqn ⦃Z : Scheme.{u}⦄ (q : Z ⟶ Y) ⦃j l : κ⦄ (a : Z ⟶ U j) (b : Z ⟶ U l)
    (ha : a ≫ p j = q) (hb : b ≫ p l = q)
    ⦃i : ι⦄ (c : Z ⟶ T i) (hc : c ≫ f i = q ≫ g) :
    E.hom q a b ha hb ≫ ((C l).e b c (by rw [← Category.assoc,hb,hc])).hom =
      ((C j).e a c (by rw [← Category.assoc,ha,hc])).hom

lemma assemble (hp : Stable P) (ff : FullOn.{u,t,w,z} P)
    (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S)
    (D : F.DescentData f) (g : Y ⟶ S) (p : ∀ j, U j ⟶ Y)
    (A : ∀ j, F.obj (.mk (op (U j)))) (hA : ∀ j, P (A j))
    (C : ∀ j, Comparison D (p j ≫ g) (A j)) :
    ∃ E : F.DescentData p, (∀ j, P (E.obj j)) ∧ Nonempty (Agreement D g E) := by
  have ex (Z : Scheme.{u}) (q : Z ⟶ Y) (j l : κ) (a : Z ⟶ U j) (b : Z ⟶ U l)
      (ha : a ≫ p j = q) (hb : b ≫ p l = q) :=
    glue_rule hp ff hf (hA j) (hA l) (pairRule (C j) (C l) a b (q ≫ g)
      (by rw [← Category.assoc,ha]) (by rw [← Category.assoc,hb]))
  choose e he using ex
  simp only [pairRule, Iso.trans_hom, Iso.symm_hom] at he
  let E : F.DescentData p :=
    { obj := A
      hom := fun Z q j l a b ha hb => (e Z q j l a b ha hb).hom
      pullHom_hom := by
        intro Z' Z k q q' hq j l a b ha hb a' b' ha' hb'
        apply local_ext hp ff hf (hA j) (hA l) (q' ≫ g)
        intro W d i c hc
        rw [pullHom_pullHom, he _ _ _ _ _ _ _ _ _ _ _ _ _ _ i c
          (by rw [Category.assoc, ← Category.assoc k,hq,hc]),
          he _ _ _ _ _ _ _ _ _ _ _ _ _ _ i c hc]
      hom_self := by
        intro Z q j a ha
        apply local_ext hp ff hf (hA j) (hA j) (q ≫ g)
        intro W d i c hc
        rw [he _ _ _ _ _ _ _ _ _ _ _ _ _ _ i c hc]
        simp [pullHom, ← Cat.Hom₂.comp_app]
      hom_comp := by
        intro Z q j l m a b r ha hb hr
        apply local_ext hp ff hf (hA j) (hA m) (q ≫ g)
        intro W d i c hc
        rw [pull_comp _ _ d _ (d ≫ b) _ rfl rfl rfl,
          he _ _ _ _ _ _ _ _ _ _ _ _ _ _ i c hc,
          he _ _ _ _ _ _ _ _ _ _ _ _ _ _ i c hc,
          he _ _ _ _ _ _ _ _ _ _ _ _ _ _ i c hc]
        simp }
  refine ⟨E,hA,⟨⟨C,?_⟩⟩⟩
  intro Z q j l a b ha hb i c hc
  have h := he Z q j l a b ha hb Z (𝟙 Z) a b (Category.id_comp _) (Category.id_comp _)
    i c (by simpa using hc)
  rw [pullHom_id] at h
  change (e Z q j l a b ha hb).hom ≫ _ = _
  rw [h,Category.assoc,Iso.inv_hom_id,Category.comp_id]

section
variable {G : Y ⟶ S} {E : F.DescentData p} (B : Agreement D G E)
  (I : (F.toDescentData p).obj N ≅ E)

def component (j : κ) : (pb (p j)).obj N ≅ E.obj j where
  hom := I.hom.hom j
  inv := I.inv.hom j
  hom_inv_id := by
    exact congrArg (fun z => Pseudofunctor.DescentData.Hom.hom z j) I.hom_inv_id
  inv_hom_id := by
    exact congrArg (fun z => Pseudofunctor.DescentData.Hom.hom z j) I.inv_hom_id

lemma component_comm (q : Z ⟶ Y) {j l : κ} (a : Z ⟶ U j) (b : Z ⟶ U l)
    (ha : a ≫ p j = q) (hb : b ≫ p l = q) :
    (expand (component I j) a q ha).hom ≫ E.hom q a b ha hb =
      (expand (component I l) b q hb).hom := by
  have h := I.hom.comm q a b ha hb
  rw [ofObj_hom] at h
  simp only [expand, Iso.trans_hom, Functor.mapIso_hom, component, Category.assoc]
  rw [h, Category.assoc, Iso.hom_inv_id_assoc]

include B in
lemma independentLift (q : Z ⟶ Y) {j l : κ} (a : Z ⟶ U j) (b : Z ⟶ U l)
    (ha : a ≫ p j = q) (hb : b ≫ p l = q) {i : ι} (c : Z ⟶ T i) (hc : c ≫ f i = q ≫ G) :
    (expand (component I j) a q ha).hom ≫
      ((B.C j).e a c (by rw [← Category.assoc, ha,hc])).hom =
    (expand (component I l) b q hb).hom ≫
      ((B.C l).e b c (by rw [← Category.assoc, hb,hc])).hom := by
  rw [← B.eqn q a b ha hb c hc, ← Category.assoc, component_comm]

def solutionRule (a : Z ⟶ Y) {i : ι} (b : Z ⟶ T i) (h : b ≫ f i = a ≫ G) :
    Rule N (D.obj i) a b p a where
  e W d r s hr hs j c hc :=
    expand (component I j) c r (hc.trans hr) ≪≫
      (B.C j).e c s (by rw [← Category.assoc,hc,← hs,Category.assoc,h,Category.assoc])
  nat W V d r s hr hs j c hc k d' r' s' hd hr' hs' l c' hc' := by
    simp only [Iso.trans_hom]
    rw [pull_comp _ _ k r' (k ≫ c) s' hr' rfl hs', expand_nat, Comparison.nat]
    exact independentLift B I r' (k ≫ c) c' (by
      rw [Category.assoc,hc,hr,hr']) (hc'.trans (by rw [← hd,Category.assoc,hr,hr'])) s'
      (by rw [← hs',← hs,Category.assoc,Category.assoc,h,← hr',← hr,Category.assoc,Category.assoc])

lemma descendComparison (hp : Stable P) (ff : FullOn.{u,v,w,z} P)
    (hf : Presieve.ofArrows U p ∈ Descent.fpqcPrecoverage Y)
    (hN : P N) (hD : ∀ i, P (D.obj i))
    (B : Agreement D G E) (I : (F.toDescentData p).obj N ≅ E) :
    Nonempty (Comparison D G N) := by
  have ex (Z : Scheme.{u}) (a : Z ⟶ Y) (i : ι) (b : Z ⟶ T i) (h : b ≫ f i = a ≫ G) :=
    glue_rule hp ff hf hN (hD i) (solutionRule B I a b h)
  choose e he using ex
  simp only [solutionRule, Iso.trans_hom] at he
  refine ⟨⟨fun Z a i b h => e Z a i b h,?_,?_⟩⟩
  · intro Z W a i b h k a' b' ha hb
    apply local_ext hp ff hf hN (hD i) a'
    intro V d j c hc
    rw [pullHom_pullHom,
      he _ _ _ _ _ _ _ _ _ _ _ j c (by rw [Category.assoc,ha,hc]),
      he _ _ _ _ _ _ _ _ _ _ _ j c hc]
  · intro Z a i l b r h hr
    apply local_ext hp ff hf hN (hD l) a
    intro V d j c hc
    rw [pull_comp _ _ d _ (d ≫ b) _ rfl rfl rfl,
      he _ _ _ _ _ _ _ _ _ _ _ j c hc, he _ _ _ _ _ _ _ _ _ _ _ j c hc,
      D.pullHom_hom d (a ≫ G) (c ≫ p j ≫ G) (by rw [← Category.assoc c,hc,Category.assoc])
        b r h hr _ _ rfl rfl, Category.assoc, Comparison.compat]
end

/-- First descend the overlaps along base changes of f. After using effectivity
of p, descend the comparisons along base changes of p. -/
theorem glue : Specs.GeoVolumeTwo.DesModulesLocal.glue.{u,t,v} := by
  intro hp ht hv ι S Y T f hf D hD g κ U p hcov eff h
  let Q : ∀ {X : Scheme.{u}}, modules.obj (.mk (op X)) → Prop :=
    fun {X} M => IsQuasicoherent (X := X) M
  have H : Stable (F := modules) Q := hp
  have Ht : FullOn.{u,t,_,_} (F := modules) Q := ht
  have Hv : FullOn.{u,v,_,_} (F := modules) Q := hv
  unfold Solution at h
  choose A hA hC using h
  obtain ⟨E,hE,⟨B⟩⟩ := assemble H Ht hf D g p A hA (fun j => (hC j).some)
  obtain ⟨N,hN,⟨I⟩⟩ := eff E hE
  exact ⟨N,hN,descendComparison H Hv hcov hN hD B I⟩

end GeoVolumeTwo.DesModulesLocal
