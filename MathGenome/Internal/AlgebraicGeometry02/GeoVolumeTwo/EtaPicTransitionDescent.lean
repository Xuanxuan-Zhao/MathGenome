import Mathlib.AlgebraicGeometry.Sites.Proetale
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModules
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPicTransitionDescent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
open CategoryTheory.Limits (ChosenPullback ChosenPullback₃)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 180000
namespace GeoVolumeTwo.EtaPicTransitionDescent
open private unitHom_ext_top pullbackSection_map pullbackUnitIso_section globalSectionEquiv
  pullbackSection_comp pullbackSection_comp_hom from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open Scheme.Modules
variable {X Y Z T : Scheme.{u}}

def gen (f : Y ⟶ X) : Γ((pullback f).obj (unit X), ⊤) :=
  pullbackSection f (M := unit X) (U := ⊤) (1 : Γ(X, ⊤))

lemma gen_one (f : Y ⟶ X) :
    (pullbackUnitIso f).hom.app ⊤ (gen f) = (1 : Γ(Y, ⊤)) :=
  (pullbackUnitIso_section f ⊤ (1 : Γ(X, ⊤))).trans (map_one (f.app ⊤).hom)

lemma one_gen (f : Y ⟶ X) :
    (pullbackUnitIso f).inv.app ⊤ (1 : Γ(Y, ⊤)) = gen f := by
  rw [← gen_one f, ← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id,
    Hom.id_app, ConcreteCategory.id_apply]

lemma gen_ext {f : Y ⟶ X} {M : Y.Modules}
    {a b : (pullback f).obj (unit X) ⟶ M}
    (h : a.app ⊤ (gen f) = b.app ⊤ (gen f)) : a = b := by
  rw [← cancel_epi (pullbackUnitIso f).inv]
  apply unitHom_ext_top
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    one_gen, h]

def send (f : Z ⟶ X) (g : Z ⟶ Y) (x : Γ(Z, ⊤)) :
    (pullback f).obj (unit X) ⟶ (pullback g).obj (unit Y) :=
  (pullbackUnitIso f).hom ≫
    ((SheafOfModules.unitHomEquiv (show SheafOfModules Z.ringCatSheaf from
      (pullback g).obj (unit Y))).trans
        (globalSectionEquiv ((pullback g).obj (unit Y)))).symm (x • gen g)

lemma send_gen (f : Z ⟶ X) (g : Z ⟶ Y) (x : Γ(Z, ⊤)) :
    (send f g x).app ⊤ (gen f) = x • gen g := by
  unfold send
  rw [Hom.comp_app, ConcreteCategory.comp_apply, gen_one]
  exact ((SheafOfModules.unitHomEquiv (show SheafOfModules Z.ringCatSheaf from
      (pullback g).obj (unit Y))).trans
        (globalSectionEquiv ((pullback g).obj (unit Y)))).apply_symm_apply _

def modMap {M N : modules.obj (.mk (op Z))} (a : M ⟶ N) :
    (show Z.Modules from M) ⟶ (show Z.Modules from N) := a

lemma pull_gen (f : Z ⟶ X) (g : Z ⟶ Y) (x : Γ(Z, ⊤))
    (k : T ⟶ Z) (a : T ⟶ X) (b : T ⟶ Y) (ha : k ≫ f = a) (hb : k ≫ g = b) :
    modMap (Z := T) (pullHom (F := modules) (M₁ := unit X) (M₂ := unit Y)
      (f₁ := f) (f₂ := g) (send f g x) k a b ha hb) = send a b (k.appTop x) := by
  subst a b
  change (pullbackComp k f).inv.app (unit X) ≫ (pullback k).map (send f g x) ≫
    (pullbackComp k g).hom.app (unit Y) = _
  apply gen_ext
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, send_gen]
  have e : ((pullbackComp k f).inv.app (unit X)).app ⊤ (gen (k ≫ f)) =
      pullbackSection k (gen f) := pullbackSection_comp k f ⊤ (M := unit X) _
  rw [e]
  refine (congrArg (((pullbackComp k g).hom.app (unit Y)).app ⊤)
    (pullbackSection_map k (send f g x) ⊤ (gen f))).trans ?_
  rw [send_gen]
  have es : pullbackSection k (x • gen g) = k.appTop x • (show Γ((pullback k).obj ((pullback g).obj (unit Y)), ⊤) from pullbackSection k (gen g)) :=
    ((pullbackPushforwardAdjunction k).unit.app ((pullback g).obj (unit Y))).app_smul x _
  rw [es, Hom.app_smul]
  exact congrArg (fun z => k.appTop x • z)
    (pullbackSection_comp_hom k g ⊤ (M := unit Y) (1 : Γ(Y, ⊤)))

def sq (a : Y ⟶ X) (b : Z ⟶ X) : ChosenPullback a b where
  pullback := Limits.pullback a b
  p₁ := Limits.pullback.fst a b
  p₂ := Limits.pullback.snd a b
  condition := Limits.pullback.condition
  isLimit := Limits.pullbackIsPullback a b

def triple {a : Y ⟶ X} {b : Z ⟶ X} {c : T ⟶ X}
    (A : ChosenPullback a b) (B : ChosenPullback b c) (C : ChosenPullback a c) :
    ChosenPullback₃ A B C where
  chosenPullback := sq A.p₂ B.p₁
  l := Classical.choice (ChosenPullback.LiftStruct.nonempty (by
    rw [Category.assoc, Category.assoc, A.condition, ← B.condition,
      ← Category.assoc _ A.p₂, ← Category.assoc _ B.p₁, (sq A.p₂ B.p₁).condition]) (by simp))

def freeOne (X : Scheme.{u}) :
    SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin 1)) ≅ unit X :=
  Limits.coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => unit X)

lemma rank_unit (X : Scheme.{u}) : IsLocallyFreeOfRank (unit X) 1 := by
  intro x
  exact ⟨⊤, trivial, ⟨restrictUnitIso (⊤ : X.Opens).ι ≪≫ (freeOne _).symm⟩⟩

lemma line {M : X.Modules} (h : IsLocallyFreeOfRank M 1) : IsLineBundle M := by
  intro x
  obtain ⟨U,hU,⟨e⟩⟩ := h x
  exact ⟨U,hU,⟨e ≪≫ freeOne _⟩⟩

variable {ι : Type u} (V : ι → Over (topObj X))
abbrev base (i : ι) := (V i).left.left
abbrev pr (i : ι) : base V i ⟶ X := (V i).left.hom
abbrev pair (i j : ι) := sq (pr V i) (pr V j)
abbrev tri (i j k : ι) := triple (pair V i j) (pair V j k) (pair V i k)

lemma cover (h : Cech.Covers V) :
    Presieve.ofArrows (base V) (pr V) ∈ Scheme.fpqcPrecoverage X := by
  apply Scheme.proetalePrecoverage_le_fpqcPrecoverage X
  apply Scheme.etalePrecoverage_le_proetalePrecoverage X
  apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
  refine ⟨fun x => ?_, fun i => (V i).left.prop⟩
  have he := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp h
  obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp (he.ge (Set.mem_univ x))
  refine ⟨i,y,?_⟩
  have eq : (V i).hom.left ≫ 𝟙 X = pr V i := (V i).hom.w
  have eq : (V i).hom.left = pr V i := (Category.comp_id (V i).hom.left).symm.trans eq
  exact (congrArg (fun f : base V i ⟶ X => f y) eq.symm).trans hy

instance prEt (i : ι) : Etale (pr V i) := (V i).left.prop
instance pairEt (i j : ι) : Etale (pair V i j).p := by
  change Etale (Limits.pullback.fst (pr V i) (pr V j) ≫ pr V i)
  infer_instance
instance triEt (i j k : ι) : Etale (tri V i j k).p := by
  have : Etale (pair V j k).p₁ :=
    inferInstanceAs (Etale (Limits.pullback.fst (pr V j) (pr V k)))
  change Etale (Limits.pullback.fst (pair V i j).p₂ (pair V j k).p₁ ≫ (pair V i j).p)
  infer_instance

variable {d : rootsDescent.{u}} (P : Torsor (Gm d X)) (s : ∀ i, Pts P (V i).left)
def coeff {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    Γ(W.left, ⊤) :=
  (show Roots 0 W.left from difference P V s j i W g f).toMul.val.val

lemma natCoeff {i j : ι} {W U : X.Etale} (f : W ⟶ (V i).left) (g : W ⟶ (V j).left)
    (k : U ⟶ W) :
    k.left.appTop (coeff V P s W f g) = coeff V P s U (k ≫ f) (k ≫ g) := by
  have h : (Gm d X).obj.map k.op (difference P V s j i W g f) =
      difference P V s j i U (k ≫ g) (k ≫ f) := by
    apply (P.principal (res P (k ≫ g) (s j))).injective
    dsimp only
    have act {A : X.Etale} (a : A ⟶ (V i).left) (b : A ⟶ (V j).left) :
        P.act (difference P V s j i A b a) (res P b (s j)) = res P a (s i) :=
      (Equiv.ofBijective _ (P.principal (res P b (s j)))).apply_symm_apply _
    rw [act]
    simp only [res, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rw [← P.restrict]
    exact congrArg (res P k) (act f g)
  exact congrArg (fun z : Roots 0 U.left => z.toMul.val.val) h

abbrev arr {i : ι} {q : Y ⟶ X} [Etale q] (a : Y ⟶ base V i) (ha : a ≫ pr V i = q) :
    Scheme.Etale.mk q ⟶ (V i).left := MorphismProperty.Over.homMk a ha trivial

abbrev objs (i : ι) : modules.obj (.mk (op (base V i))) := unit (base V i)
abbrev theta (i j : ι) :
    (modules.map (pair V i j).p₁.op.toLoc).toFunctor.obj (objs V i) ⟶
    (modules.map (pair V i j).p₂.op.toLoc).toFunctor.obj (objs V j) :=
  send (pair V i j).p₁ (pair V i j).p₂ (coeff V P s (Scheme.Etale.mk (pair V i j).p)
    (arr V _ (pair V i j).hp₁) (arr V _ (pair V i j).hp₂))

lemma theta_test {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    modMap (Z := W.left) (pullHom' (F := modules) (sq := pair V) (obj := objs V)
      (obj' := objs V) (theta V P s) W.hom (i₁ := i) (i₂ := j) f.left g.left f.w g.w) =
      send f.left g.left (coeff V P s W f g) := by
  let A := pair V i j
  obtain ⟨k,hk,hl⟩ := A.isPullback.exists_lift f.left g.left (f.w.trans g.w.symm)
  rw [pullHom'_eq_pullHom (F := modules) (sq := pair V) (obj := objs V) (obj' := objs V) (theta V P s) W.hom (i₁ := i) (i₂ := j) f.left g.left k f.w g.w hk hl]
  refine (pull_gen A.p₁ A.p₂ _ k _ _ hk hl).trans ?_
  let t : W ⟶ Scheme.Etale.mk A.p := MorphismProperty.Over.homMk k
    (by change k ≫ A.p = W.hom; rw [← A.hp₁, ← Category.assoc, hk]; exact f.w) trivial
  have ef : t ≫ arr V _ A.hp₁ = f := MorphismProperty.Over.Hom.ext hk
  have eg : t ≫ arr V _ A.hp₂ = g := MorphismProperty.Over.Hom.ext hl
  have e := natCoeff V P s (arr V _ A.hp₁) (arr V _ A.hp₂) t
  rw [ef, eg] at e
  exact congrArg (send f.left g.left) e

lemma send_comp {R : Scheme.{u}} (a : T ⟶ X) (b : T ⟶ Y) (c : T ⟶ R)
    (x y : Γ(T, ⊤)) : send a b x ≫ send b c y = send a c (x*y) := by
  apply gen_ext
  rw [Hom.comp_app, ConcreteCategory.comp_apply, send_gen, Hom.app_smul, send_gen,
    send_gen, mul_smul]

lemma send_id (a : Y ⟶ X) : send a a 1 = 𝟙 _ := by
  apply gen_ext
  rw [send_gen, one_smul, Hom.id_app, ConcreteCategory.id_apply]

def test {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    (pullback f.left).obj (unit (base V i)) ⟶ (pullback g.left).obj (unit (base V j)) :=
  modMap (Z := W.left) (pullHom' (F := modules) (sq := pair V) (obj := objs V)
      (obj' := objs V) (theta V P s) W.hom (i₁ := i) (i₂ := j) f.left g.left f.w g.w)

lemma test_eq {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    test V P s W f g = send f.left g.left (coeff V P s W f g) :=
  theta_test V P s W f g

lemma test_self {i : ι} (W : X.Etale) (f : W ⟶ (V i).left) :
    test V P s W f f = 𝟙 _ := by
  have h : difference P V s i i W f f = 0 := by
    apply (P.principal (res P f (s i))).injective
    exact ((Equiv.ofBijective _ (P.principal (res P f (s i)))).apply_symm_apply _).trans
      (P.zero _).symm
  rw [test_eq, coeff, h]
  exact send_id _

lemma coeff_comp {i j k : ι} (W : X.Etale) (f : W ⟶ (V i).left)
    (g : W ⟶ (V j).left) (l : W ⟶ (V k).left) :
    coeff V P s W f g * coeff V P s W g l = coeff V P s W f l := by

  have h : difference P V s j i W g f + difference P V s k j W l g =
      difference P V s k i W l f := by
    apply (P.principal (res P l (s k))).injective
    dsimp only
    rw [P.add]
    have act (m n : ι) (a : W ⟶ (V m).left) (b : W ⟶ (V n).left) :
        P.act (difference P V s m n W a b) (res P a (s m)) = res P b (s n) :=
      (Equiv.ofBijective _ (P.principal (res P a (s m)))).apply_symm_apply _
    rw [act, act, act]
  exact congrArg (fun z : Roots 0 W.left => z.toMul.val.val) h

lemma test_comp {i j k : ι} (W : X.Etale) (f : W ⟶ (V i).left)
    (g : W ⟶ (V j).left) (l : W ⟶ (V k).left) :
    test V P s W f g ≫ test V P s W g l = test V P s W f l := by
  rw [test_eq, test_eq, test_eq, send_comp, coeff_comp]

lemma modMap_comp {A B C : modules.obj (.mk (op Y))} (a : A ⟶ B) (b : B ⟶ C) :
    modMap (Z := Y) (a ≫ b) = modMap (Z := Y) a ≫ modMap (Z := Y) b := rfl

lemma modMap_inj {A B : modules.obj (.mk (op Y))} {a b : A ⟶ B}
    (h : modMap (Z := Y) a = modMap (Z := Y) b) : a = b := h

abbrev tested {i j : ι} (q : Y ⟶ X) (a : Y ⟶ base V i) (b : Y ⟶ base V j)
    (ha : a ≫ pr V i = q) (hb : b ≫ pr V j = q) :=
  pullHom' (F := modules) (sq := pair V) (obj := objs V) (obj' := objs V)
    (theta V P s) q (i₁ := i) (i₂ := j) a b ha hb

lemma tested_eq {i j : ι} (q : Y ⟶ X) [Etale q] (a : Y ⟶ base V i)
    (b : Y ⟶ base V j) (ha : a ≫ pr V i = q) (hb : b ≫ pr V j = q) :
    modMap (Z := Y) (tested V P s q a b ha hb) =
      test V P s (Scheme.Etale.mk q) (arr V a ha) (arr V b hb) := rfl

lemma tested_comp {i j k : ι} (q : Y ⟶ X) [Etale q] (a : Y ⟶ base V i)
    (b : Y ⟶ base V j) (c : Y ⟶ base V k)
    (ha : a ≫ pr V i = q) (hb : b ≫ pr V j = q) (hc : c ≫ pr V k = q) :
    tested V P s q a b ha hb ≫ tested V P s q b c hb hc = tested V P s q a c ha hc :=
  by
    apply modMap_inj (Y := Y)
    rw [modMap_comp, tested_eq, tested_eq, tested_eq]
    exact test_comp V P s _ _ _ _

lemma tested_self (i : ι) :
    pullHom' (F := modules) (sq := pair V) (obj := objs V) (obj' := objs V) (theta V P s) (pr V i) (i₁ := i) (i₂ := i) (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) = 𝟙 _ :=
  test_self V P s (V i).left (𝟙 _)

def fromTests (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1}) {B : ι → Scheme.{u}} {p : ∀ i, B i ⟶ X}
    (A : ∀ i j, ChosenPullback (p i) (p j))
    (D : ∀ i j k, ChosenPullback₃ (A i j) (A j k) (A i k))
    (et : ∀ i j k, Etale (D i j k).p)
    (O : ∀ i, F.obj (.mk (op (B i))))
    (H : ∀ i j, (F.map (A i j).p₁.op.toLoc).toFunctor.obj (O i) ⟶
      (F.map (A i j).p₂.op.toLoc).toFunctor.obj (O j))
    (hs : ∀ i, pullHom' H (p i) (𝟙 (B i)) (𝟙 (B i)) = 𝟙 _)
    (hc : ∀ {Y : Scheme.{u}} {i j k : ι} (q : Y ⟶ X) [Etale q]
      (a : Y ⟶ B i) (b : Y ⟶ B j) (c : Y ⟶ B k)
      (ha : a ≫ p i = q) (hb : b ≫ p j = q) (ht : c ≫ p k = q),
      pullHom' H q a b ha hb ≫ pullHom' H q b c hb ht = pullHom' H q a c ha ht) :
    Data F A D where
  obj := O
  hom := H
  pullHom'_hom_self := hs
  pullHom'_hom_comp i j k :=
    @hc _ i j k _ (et i j k) (D i j k).p₁ (D i j k).p₂ (D i j k).p₃
      (by simp) (by simp) (by simp)

def datum : Data modules (pair V) (tri V) :=
  fromTests modules (pair V) (tri V) (triEt V) (objs V) (theta V P s)
    (tested_self V P s) (fun {Y i j k} => tested_comp (Y := Y) V P s (i := i) (j := j) (k := k))

def comparison (M : X.Modules) (a : Z ⟶ Y) (p : Y ⟶ X) (q : Z ⟶ X)
    (h : a ≫ p = q) : (pullback a).obj ((pullback p).obj M) ≅ (pullback q).obj M :=
  ((pullbackComp a p ≪≫ pullbackCongr h).app M)

def modIso {A B : modules.obj (.mk (op Y))} (a : A ≅ B) :
    (show Y.Modules from A) ≅ (show Y.Modules from B) := a

lemma mod_inv {A B : modules.obj (.mk (op Y))} (a : A ≅ B) :
    modMap (Z := Y) a.inv = (modIso (Y := Y) a).inv := rfl

lemma compare_iter (M : X.Modules) (a : Z ⟶ Y) (p : Y ⟶ X) (q : Z ⟶ X)
    (h : a ≫ p = q) :
    modIso (Y := Z) (
      DesModulesLocal.iter (F := modules) M p a q h) = (comparison M a p q h).symm := by
  subst q
  simp [comparison, pullbackCongr]
  rfl

abbrev globalData (M : X.Modules) := (restriction modules (pair V) (tri V)).obj M
variable {M : X.Modules} (e : datum V P s ≅ globalData V M)

def basis (i : ι) : unit (base V i) ≅ (pullback (pr V i)).obj M where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := congrArg (fun a => a.hom i) e.hom_inv_id
  inv_hom_id := congrArg (fun a => a.hom i) e.inv_hom_id

lemma abstractComm (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1})
    {B : ι → Scheme.{u}} {p : ∀ i, B i ⟶ X}
    {A : ∀ i j, ChosenPullback (p i) (p j)}
    {D : ∀ i j k, ChosenPullback₃ (A i j) (A j k) (A i k)}
    {L : F.obj (.mk (op X))} {E : Data F A D}
    (z : E ⟶ (restriction F A D).obj L)
    {i j : ι} (q : Y ⟶ X) (a : Y ⟶ B i) (b : Y ⟶ B j)
    (ha : a ≫ p i = q) (hb : b ≫ p j = q) :
    (F.map a.op.toLoc).toFunctor.map (z.hom i) ≫
      (DesModulesLocal.iter (F := F) L (p i) a q ha).inv =
    pullHom' E.hom q a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map (z.hom j) ≫
      (DesModulesLocal.iter (F := F) L (p j) b q hb).inv := by
  have h := Pseudofunctor.DescentData'.comm z q a b ha hb
  change _ ≫ pullHom' (ofDescentData A D ((F.toDescentData p).obj L)).hom q a b ha hb = _ at h
  rw [pullHom'_ofDescentData_hom, DesModulesLocal.ofObj_hom, ← Category.assoc,
    ← Iso.eq_comp_inv, Category.assoc] at h
  exact h

lemma map_basis {i : ι} (W : X.Etale) (f : W ⟶ (V i).left) :
    modMap (Z := W.left) ((modules.map f.left.op.toLoc).toFunctor.map (e.hom.hom i)) =
      (pullback f.left).map (basis V P s e i).hom := rfl

lemma test_datum {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    modMap (Z := W.left) (pullHom' (sq := pair V) (datum V P s).hom W.hom
      (i₁ := i) (i₂ := j) f.left g.left f.w g.w) = test V P s W f g := rfl

lemma modSquare {A B C D E : modules.obj (.mk (op Y))}
    {a : A ⟶ B} {b : B ⟶ E} {c : A ⟶ C} {d : C ⟶ D} {l : D ⟶ E}
    (h : a ≫ b = c ≫ d ≫ l)
    {a' : (show Y.Modules from A) ⟶ (show Y.Modules from B)}
    {b' : (show Y.Modules from B) ⟶ (show Y.Modules from E)}
    {c' : (show Y.Modules from A) ⟶ (show Y.Modules from C)}
    {d' : (show Y.Modules from C) ⟶ (show Y.Modules from D)}
    {l' : (show Y.Modules from D) ⟶ (show Y.Modules from E)}
    (ha : modMap (Z := Y) a = a') (hb : modMap (Z := Y) b = b')
    (hc : modMap (Z := Y) c = c') (hd : modMap (Z := Y) d = d')
    (hl : modMap (Z := Y) l = l') : a' ≫ b' = c' ≫ d' ≫ l' := by
  subst a' b' c' d' l'
  exact h

lemma iter_inv (M : X.Modules) (a : Z ⟶ Y) (p : Y ⟶ X) (q : Z ⟶ X)
    (h : a ≫ p = q) :
    modMap (Z := Z) (DesModulesLocal.iter (F := modules) M p a q h).inv =
      (comparison M a p q h).hom := by
  rw [mod_inv, compare_iter]
  rfl

lemma basis_comm {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    (pullback f.left).map (basis V P s e i).hom ≫ (comparison M f.left (pr V i) W.hom f.w).hom =
    send f.left g.left (coeff V P s W f g) ≫ (pullback g.left).map (basis V P s e j).hom ≫
      (comparison M g.left (pr V j) W.hom g.w).hom := by
  have h := abstractComm modules (L := M) e.hom (i := i) (j := j) W.hom
    f.left g.left f.w g.w
  exact modSquare (Y := W.left) h (map_basis V P s e W f)
    (iter_inv M f.left (pr V i) W.hom f.w)
    ((test_datum V P s W f g).trans (test_eq V P s W f g))
    (map_basis V P s e W g) (iter_inv M g.left (pr V j) W.hom g.w)

lemma values {i j : ι} (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    coeff V P s W f g • (comparison M g.left (pr V j) W.hom g.w).hom.app ⊤
      (pullbackSection g.left ((basis V P s e j).hom.app ⊤ (1 : Γ(base V j, ⊤)))) =
    (comparison M f.left (pr V i) W.hom f.w).hom.app ⊤
      (pullbackSection f.left ((basis V P s e i).hom.app ⊤ (1 : Γ(base V i, ⊤)))) := by
  have h := congrArg (fun a => Hom.app a ⊤ (gen f.left)) (basis_comm V P s e W f g)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, send_gen, Hom.app_smul] at h
  have hh {m : ι} (l : W ⟶ (V m).left) :
      ((pullback l.left).map (basis V P s e m).hom).app ⊤ (gen l.left) =
      pullbackSection l.left ((basis V P s e m).hom.app ⊤ (1 : Γ(base V m, ⊤))) :=
    pullbackSection_map l.left (basis V P s e m).hom ⊤ (1 : Γ(base V m, ⊤))
  rw [hh f, hh g] at h
  exact h.symm

theorem transition : Specs.GeoVolumeTwo.EtaPicTransitionDescent.transition.{u} := by
  intro d X P ι V hv s
  obtain ⟨M,hM,⟨e⟩⟩ := (DesModules.fixedRank.{u,u} 1 (pr V) (cover V hv)
    (pair V) (tri V)).2.2 (datum V P s) (fun i => rank_unit (base V i))
  refine ⟨⟨M, line hM⟩, basis V P s e.symm, ?_⟩
  intro i j W f g
  exact values V P s e.symm W g f

end GeoVolumeTwo.EtaPicTransitionDescent
