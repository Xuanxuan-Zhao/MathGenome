import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopAnalytic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open GeoVolumeTwo.AnalyticD
namespace GeoVolumeTwo.SpencerInjectives
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {T : TopCat.{0}} {O : Functions T} {U V W : Opens T}

class ClosedOps (O : Functions T) : Prop where
  add {U : Opens T} {P Q : Operator O U} : DifferentialOperator P →
    DifferentialOperator Q → DifferentialOperator (P+Q)
  mul {U : Opens T} {P Q : Operator O U} : DifferentialOperator P →
    DifferentialOperator Q → DifferentialOperator (P*Q)
  res {U V : Opens T} (h : V ≤ U) {P : Operator O U} :
    DifferentialOperator P → DifferentialOperator (cut h P)
  fn {U : Opens T} (f : Sec O.F U) : DifferentialOperator (times O f)

lemma rr (J : Sh T) (h : V ≤ U) (k : W ≤ V) (s : Sec J U) :
    restrict J k (restrict J h s) = restrict J (k.trans h) s := by
  unfold restrict
  rw [← ModuleCat.comp_apply, ← J.obj.map_comp]
  rfl

lemma rid (J : Sh T) (s : Sec J U) : restrict J (le_refl U) s = s := by
  change J.obj.map (𝟙 (op U)) s = _
  rw [J.obj.map_id]
  rfl

lemma tadd (f g : Sec O.F U) : times O (f+g) = times O f + times O g := by
  funext W
  apply LinearMap.ext
  intro s
  apply O.faithful
  change O.ev _ (O.mul (restrict O.F W.property (f+g)) s) =
    O.ev _ (O.mul (restrict O.F W.property f) s + O.mul (restrict O.F W.property g) s)
  rw [map_add,map_add,O.product,O.product,O.product,map_add,add_mul]

lemma tsmul (c : ℂ) (f : Sec O.F U) : times O (c • f) = c • times O f := by
  funext W
  apply LinearMap.ext
  intro s
  apply O.faithful
  change O.ev _ (O.mul (restrict O.F W.property (c • f)) s) =
    O.ev _ (c • O.mul (restrict O.F W.property f) s)
  rw [map_smul,map_smul,O.product,O.product,map_smul,smul_mul_assoc]

lemma tone (O : Functions T) (U : Opens T) : times O (O.one U) = 1 := by
  funext W
  apply LinearMap.ext
  intro s
  apply O.faithful
  change O.ev _ (O.mul (restrict O.F W.property (O.one U)) s) = O.ev _ s
  rw [O.product]
  have e : O.ev _ (restrict O.F W.property (O.one U)) = 1 := by
    funext x
    rw [O.natural,O.unit]
    rfl
  rw [e,one_mul]

lemma tmul (f g : Sec O.F U) : times O (O.mul f g) = times O f * times O g := by
  funext W
  apply LinearMap.ext
  intro s
  apply O.faithful
  change O.ev _ (O.mul (restrict O.F W.property (O.mul f g)) s) =
    O.ev _ (O.mul (restrict O.F W.property f) (O.mul (restrict O.F W.property g) s))
  rw [O.product,O.product,O.product,← mul_assoc]
  congr 1
  funext x
  rw [Pi.mul_apply,O.natural,O.natural,O.natural,O.product]
  rfl

lemma tcut (h : V ≤ U) (f : Sec O.F U) :
    cut h (times O f) = times O (restrict O.F h f) := by
  funext W
  unfold cut times
  rw [rr]

variable [ClosedOps O]
open ClosedOps

lemma dopScalar (c : ℂ) {P : Operator O U} (p : DifferentialOperator P) :
    DifferentialOperator (c • P) := by
  have t := mul (fn (c • O.one U)) p
  rwa [tsmul,tone,smul_mul_assoc,one_mul] at t

def ops (O : Functions T) [ClosedOps O] (U : Opens T) : Submodule ℂ (Operator O U) where
  carrier := {P | DifferentialOperator P}
  add_mem' := fun p q => ClosedOps.add p q
  zero_mem' := by
    simpa using dopScalar (0 : ℂ) (fn (O.one U))
  smul_mem' := fun c _ p => dopScalar c p

def rest (h : V ≤ U) (P : ops O U) : ops O V := ⟨cut h P.val, res h P.property⟩

variable (O) (J : Sh T)
def families (U : Opens T) :
    Submodule ℂ (∀ V : Set.Iic U, ops O V.val →ₗ[ℂ] Sec J V.val) where
  carrier := {g | ∀ V (h : V ≤ U) (P : ops O V) W (k : W ≤ V),
    restrict J k (g ⟨V,h⟩ P) = g ⟨W,k.trans h⟩ (rest k P)}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := by
    intro g l a b V h P W k
    change restrict J k (g ⟨V,h⟩ P + l ⟨V,h⟩ P) = _ + _
    rw [map_add,a V h P W k,b V h P W k]
  smul_mem' := by
    intro c g a V h P W k
    change restrict J k (c • g ⟨V,h⟩ P) = c • _
    rw [map_smul,a V h P W k]

def pull (h : V ≤ U) : families O J U →ₗ[ℂ] families O J V where
  toFun g := ⟨fun W => g.val ⟨_,W.property.trans h⟩, fun W k => g.property W (k.trans h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre : TopCat.Presheaf Vec T where
  obj U := ModuleCat.of ℂ (families O J U.unop)
  map f := ModuleCat.ofHom (pull O J (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl


variable {O J}
variable {ι : Type} {D : ι → Opens T}
  (f : ∀ i, families O J (D i))
  (hf : TopCat.Presheaf.IsCompatible (pre O J) D f)

lemma agree (hf : TopCat.Presheaf.IsCompatible (pre O J) D f)
    (i j : ι) (h : V ≤ D i) (k : V ≤ D j) :
    (f i).val ⟨V,h⟩ = (f j).val ⟨V,k⟩ :=
  congrArg (fun g : families O J (D i ⊓ D j) => g.val ⟨V,le_inf h k⟩) (hf i j)

def pieces (s : ops O V) (i : ι) : Sec J (V ⊓ D i) :=
  (f i).val ⟨V ⊓ D i,show V ⊓ D i ≤ D i from inf_le_right⟩ (rest inf_le_left s)

lemma cover (h : V ≤ iSup D) : V ≤ ⨆ i, V ⊓ D i := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h hx)
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

lemma pieceRes (s : ops O V) (i : ι) (k : W ≤ V ⊓ D i) :
    restrict J k (pieces f s i) =
      (f i).val ⟨W,k.trans inf_le_right⟩ (rest (k.trans inf_le_left) s) := by
  unfold pieces
  rw [(f i).property _ inf_le_right _ W k]
  rfl

include hf in
lemma glueExists (h : V ≤ iSup D) (s : ops O V) :
    ∃ t : Sec J V, ∀ i, restrict J (show V ⊓ D i ≤ V from inf_le_left) t = pieces f s i := by
  have hc : TopCat.Presheaf.IsCompatible J.obj (fun i => V ⊓ D i) (pieces f s) := by
    intro i j
    let W := (V ⊓ D i) ⊓ (V ⊓ D j)
    have a : W ≤ V ⊓ D i := inf_le_left
    have b : W ≤ V ⊓ D j := inf_le_right
    change restrict J a (pieces f s i) = restrict J b (pieces f s j)
    rw [pieceRes,pieceRes,agree f hf i j (a.trans inf_le_right) (b.trans inf_le_right)]
  exact (J.existsUnique_gluing' (fun i => V ⊓ D i) V (fun _ => homOfLE inf_le_left)
    (cover h) (pieces f s) hc).exists

lemma eqCover (F : Sh T) (h : V ≤ iSup D) {s t : Sec F V}
    (e : ∀ i, restrict F (show V ⊓ D i ≤ V from inf_le_left) s = restrict F inf_le_left t) :
    s = t :=
  F.eq_of_locally_eq' (fun i => V ⊓ D i) V (fun _ => homOfLE inf_le_left) (cover h) s t e

def glue (hf : TopCat.Presheaf.IsCompatible (pre O J) D f)
    (h : V ≤ iSup D) : ops O V →ₗ[ℂ] Sec J V where
  toFun s := (glueExists f hf h s).choose
  map_add' s t := by
    apply eqCover J h
    intro i
    rw [map_add,(glueExists f hf h _).choose_spec i,(glueExists f hf h s).choose_spec i,
      (glueExists f hf h t).choose_spec i]
    unfold pieces
    exact map_add ((f i).val ⟨V ⊓ D i,show V ⊓ D i ≤ D i from inf_le_right⟩) (rest inf_le_left s) (rest inf_le_left t)
  map_smul' c s := by
    apply eqCover J h
    intro i
    rw [map_smul,(glueExists f hf h _).choose_spec i,(glueExists f hf h s).choose_spec i]
    unfold pieces
    exact map_smul ((f i).val ⟨V ⊓ D i,show V ⊓ D i ≤ D i from inf_le_right⟩) c (rest inf_le_left s)

include hf
lemma glueRes (h : V ≤ iSup D) (s : ops O V) (i : ι) (k : W ≤ V) (l : W ≤ D i) :
    restrict J k (glue f hf h s) = (f i).val ⟨W,l⟩ (rest k s) := by
  have e : restrict J (show V ⊓ D i ≤ V from inf_le_left) (glue f hf h s) =
    pieces f s i := (glueExists f hf h s).choose_spec i
  have r := pieceRes f s i (le_inf k l)
  rw [← e,rr] at r
  exact r

def glued (hf : TopCat.Presheaf.IsCompatible (pre O J) D f) : families O J (iSup D) := by
  refine ⟨fun V => glue f hf V.property,?_⟩
  intro V h s W k
  apply eqCover J (k.trans h)
  intro i
  have a : W ⊓ D i ≤ W := inf_le_left
  have b : W ⊓ D i ≤ D i := inf_le_right
  change restrict J a (restrict J k (glue f hf h s)) =
    restrict J a (glue f hf (k.trans h) (rest k s))
  rw [rr,glueRes f hf _ _ i _ b,glueRes f hf _ _ i _ b]
  rfl

lemma glueSpec : TopCat.Presheaf.IsGluing (pre O J) D f (glued f hf) := by
  intro i
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro s
  have e := glueRes f hf (V.property.trans (le_iSup D i)) s i (le_refl V.val) V.property
  rw [rid] at e
  exact e

lemma glueUnique (g : families O J (iSup D))
    (hg : TopCat.Presheaf.IsGluing (pre O J) D f g) : g = glued f hf := by
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro s
  apply eqCover J V.property
  intro i
  have a : V.val ⊓ D i ≤ V.val := inf_le_left
  have b : V.val ⊓ D i ≤ D i := inf_le_right
  change restrict J a (g.val V s) = restrict J a (glue f hf V.property s)
  rw [glueRes f hf _ _ i _ b,g.property _ V.property s _ a]
  exact congrArg (fun z : families O J (D i) => z.val ⟨_,b⟩ (rest a s)) (hg i)
omit hf

def sheaf (O : Functions T) [ClosedOps O] (J : Sh T) : Sh T := by
  refine ⟨pre O J,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι D f hf
  exact ⟨glued f hf,glueSpec f hf,glueUnique f hf⟩


def right (P : ops O U) : Module.End ℂ (ops O U) where
  toFun Q := ⟨Q.val * P.val, ClosedOps.mul Q.property P.property⟩
  map_add' Q R := Subtype.ext (add_mul Q.val R.val P.val)
  map_smul' c Q := Subtype.ext (smul_mul_assoc c Q.val P.val)

def act (J : Sh T) (P : ops O U) : Module.End ℂ (families O J U) where
  toFun g := ⟨fun V => (g.val V).comp (right (rest V.property P)),
    fun V h Q W k => g.property V h (right (rest h P) Q) W k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma actAdd (J : Sh T) (P Q : ops O U) :
    act J (P+Q) = act J P + act J Q := by
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro R
  have e : right (rest V.property (P+Q)) R =
      right (rest V.property P) R + right (rest V.property Q) R :=
    Subtype.ext (mul_add R.val (cut V.property P.val) (cut V.property Q.val))
  exact (congrArg (g.val V) e).trans (map_add _ _ _)

lemma actMul (J : Sh T) (P Q : ops O U) :
    act J ⟨P.val * Q.val,ClosedOps.mul P.property Q.property⟩ = act J P * act J Q := by
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro R
  apply congrArg (g.val V)
  exact Subtype.ext (mul_assoc R.val (cut V.property P.val) (cut V.property Q.val)).symm

def scalar (J : Sh T) : Sec O.F U →ₗ[ℂ] Module.End ℂ (families O J U) where
  toFun f := act J ⟨times O f,fn f⟩
  map_add' f g := by
    rw [← actAdd]
    exact congrArg (act J) (Subtype.ext (tadd f g))
  map_smul' c f := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro R
    have e : right (rest V.property (⟨times O (c • f),fn _⟩ : ops O U)) R =
        c • right (rest V.property (⟨times O f,fn _⟩ : ops O U)) R := by
      apply Subtype.ext
      change R.val * cut V.property (times O (c • f)) = c • (R.val * cut V.property (times O f))
      rw [tsmul,← mul_smul_comm]
      rfl
    exact (congrArg (g.val V) e).trans (map_smul _ _ _)


def coind (O : Functions T) [ClosedOps O] (J : Sh T) : DModule O := by
  classical
  refine {
    F := sheaf O J
    mul := scalar J
    unit := ?_
    product := ?_
    natural := ?_
    act := fun P => if p : DifferentialOperator P then act J ⟨P,p⟩ else 0
    outside := ?_
    add := ?_
    comp := ?_
    functions := ?_
    localAction := ?_ }
  · intro U
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro R
    change (g : families O J U).val V (right (rest V.property
      (⟨times O (O.one U),fn _⟩ : ops O U)) R) = g.val V R
    apply congrArg (g.val V)
    apply Subtype.ext
    change R.val * cut V.property (times O (O.one U)) = R.val
    rw [tone]
    exact mul_one _
  · intro U f g
    exact (congrArg (act J) (Subtype.ext (tmul f g))).trans
      (actMul J ⟨times O f,fn _⟩ ⟨times O g,fn _⟩)
  · intro U V h f s
    have e : rest h (⟨times O f,fn f⟩ : ops O U) = ⟨times O (restrict O.F h f),fn _⟩ := Subtype.ext (tcut h f)
    exact congrArg (fun P : ops O V => act J P (pull O J h s))
      e
  · intro U P p
    rw [dite_eq_right p]
  · intro U P Q p q
    rw [dite_eq_left (ClosedOps.add p q),dite_eq_left p,dite_eq_left q]
    exact actAdd J ⟨P,p⟩ ⟨Q,q⟩
  · intro U P Q p q
    rw [dite_eq_left (ClosedOps.mul p q),dite_eq_left p,dite_eq_left q]
    exact actMul J ⟨P,p⟩ ⟨Q,q⟩
  · intro U f
    rw [dite_eq_left (fn f)]
    rfl
  · intro U V h P p s
    rw [dite_eq_left p,dite_eq_left (res h p)]
    rfl

lemma coact (P : ops O U) (s : families O J U) :
    (coind O J).act P.val s = act J P s := by
  classical
  change (if p : DifferentialOperator P.val then act J ⟨P.val,p⟩ else 0) s = _
  rw [dite_eq_left (show DifferentialOperator P.val from P.property)]

omit [ClosedOps O] in
lemma aone (M : DModule O) : M.act (1 : Operator O U) = 1 := by
  rw [← tone O U,M.functions,M.unit]

lemma asmul (M : DModule O) (c : ℂ) (P : ops O U) :
    M.act (c • P.val) = c • M.act P.val := by
  have e := M.comp _ _ (fn (c • O.one U)) P.property
  rw [M.functions,map_smul,M.unit,tsmul,tone,smul_mul_assoc,one_mul,
    smul_mul_assoc,one_mul] at e
  exact e

variable {A B : DModule O}
lemma nat {F G : Sh T} (b : F ⟶ G) (h : V ≤ U) (s : Sec F U) :
    restrict G h (b.hom.app (op U) s) = b.hom.app (op V) (restrict F h s) :=
  congrArg (fun u : F.obj.obj (op U) ⟶ G.obj.obj (op V) => u s)
    (b.hom.naturality (homOfLE h).op).symm

def liftSec (A : DModule O) (b : A.F ⟶ J) (s : Sec A.F U) : families O J U := by
  refine ⟨fun V => {
    toFun := fun P => b.hom.app (op V.val) (A.act P.val (restrict A.F V.property s))
    map_add' := ?_
    map_smul' := ?_ },?_⟩
  · intro P Q
    rw [Submodule.coe_add,A.add _ _ P.property Q.property,LinearMap.add_apply,map_add]
  · intro c P
    rw [Submodule.coe_smul_of_tower,asmul A c P,LinearMap.smul_apply,map_smul]
    rfl
  · intro V h P W k
    change restrict J k (b.hom.app (op V) (A.act P.val (restrict A.F h s))) = _
    rw [nat b,A.localAction k _ P.property,rr]
    rfl


lemma famExt {x y : families O J U}
    (e : ∀ V (h : V ≤ U) (P : ops O V), x.val ⟨V,h⟩ P = y.val ⟨V,h⟩ P) : x = y :=
  Subtype.ext (funext fun V => LinearMap.ext (e V.val V.property))

lemma shExt {F G : Sh T} {x y : F ⟶ G}
    (e : ∀ U (s : Sec F U), x.hom.app (op U) s = y.hom.app (op U) s) : x = y := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ConcreteCategory.hom_ext _ _ (e U.unop)

def liftLin (A : DModule O) (b : A.F ⟶ J) :
    Sec A.F U →ₗ[ℂ] families O J U where
  toFun := liftSec A b
  map_add' s t := by
    apply famExt
    intro V h P
    change b.hom.app (op V) (A.act P.val (restrict A.F h (s+t))) = _
    rw [map_add,map_add,map_add]
    rfl
  map_smul' c s := by
    apply famExt
    intro V h P
    change b.hom.app (op V) (A.act P.val (restrict A.F h (c • s))) = _
    rw [map_smul,map_smul,map_smul]
    rfl

def lift (A : DModule O) (b : A.F ⟶ J) : A.F ⟶ (coind O J).F := by
  refine ⟨{ app := fun _ => ModuleCat.ofHom (liftLin A b), naturality := ?_ }⟩
  intro X Y u
  apply ConcreteCategory.hom_ext
  intro s
  apply famExt
  intro W k P
  let h : Y.unop ≤ X.unop := leOfHom u.unop
  change b.hom.app (op W) (A.act P.val (restrict A.F k (restrict A.F h s))) = _
  rw [rr]
  rfl

lemma liftD (A : DModule O) (b : A.F ⟶ J) :
    LinearOverD (L := A) (N := coind O J) (lift A b) := by
  intro U P p s
  refine Eq.trans ?_ (coact (J := J) ⟨P,p⟩ (liftSec A b s)).symm
  apply famExt
  intro V h Q
  change b.hom.app (op V) (A.act Q.val (restrict A.F h (A.act P s))) =
    b.hom.app (op V) (A.act (Q.val * cut h P) (restrict A.F h s))
  rw [A.localAction h _ p,A.comp _ _ Q.property (res h p)]
  rfl

def ident (O : Functions T) [ClosedOps O] (U : Opens T) : ops O U :=
  ⟨1,by rw [← tone O U]; exact fn _⟩

def evLin (O : Functions T) [ClosedOps O] (J : Sh T) (U : Opens T) :
    families O J U →ₗ[ℂ] Sec J U where
  toFun g := g.val ⟨U,le_refl U⟩ (ident O U)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ev (O : Functions T) [ClosedOps O] (J : Sh T) : (coind O J).F ⟶ J := by
  refine ⟨{ app := fun U => ModuleCat.ofHom (evLin O J U.unop), naturality := ?_ }⟩
  intro X Y u
  apply ConcreteCategory.hom_ext
  intro g
  exact ((show families O J X.unop from g).property _ (le_refl _) (ident O _) _
    (leOfHom u.unop)).symm

lemma lift_ev (A : DModule O) (b : A.F ⟶ J) : lift A b ≫ ev O J = b := by
  apply shExt
  intro U s
  change b.hom.app (op U) (A.act 1 (restrict A.F (le_refl U) s)) = _
  rw [rid,aone]
  rfl

lemma ev_act (P : ops O U) (s : families O J U) :
    evLin O J U ((coind O J).act P.val s) = s.val ⟨U,le_refl U⟩ P := by
  rw [coact P s]
  apply congrArg (s.val ⟨U,le_refl U⟩)
  exact Subtype.ext (one_mul P.val)

lemma ev_lift (f : A.F ⟶ (coind O J).F)
    (hf : LinearOverD (L := A) (N := coind O J) f) : lift A (f ≫ ev O J) = f := by
  apply shExt
  intro U s
  apply famExt
  intro V h P
  change evLin O J V (f.hom.app (op V) (A.act P.val (restrict A.F h s))) = _
  rw [hf _ P.property,← nat f,ev_act]
  rfl

lemma pre_lift (i : A.F ⟶ B.F) (hi : LinearOverD (L := A) (N := B) i)
    (b : B.F ⟶ J) : i ≫ lift B b = lift A (i ≫ b) := by
  apply shExt
  intro U s
  apply famExt
  intro V h P
  change b.hom.app (op V) (B.act P.val (restrict B.F h (i.hom.app (op U) s))) =
    b.hom.app (op V) (i.hom.app (op V) (A.act P.val (restrict A.F h s)))
  rw [nat i,hi _ P.property]

lemma inj (O : Functions T) [ClosedOps O] (J : Sh T) [Injective J] :
    DInjective (coind O J) := by
  intro A B i m hi f hf
  refine ⟨lift B (Injective.factorThru (f ≫ ev O J) i),liftD _ _,?_⟩
  rw [pre_lift i hi,Injective.comp_factorThru,ev_lift f hf]


lemma lift_zero (A : DModule O) (J : Sh T) : lift A (0 : A.F ⟶ J) = 0 := by
  apply shExt
  intro U s
  apply famExt
  intro V h P
  rfl

omit [ClosedOps O] in
lemma zeroD (A B : DModule O) : LinearOverD (L := A) (N := B) 0 := by
  intro U P _ s
  exact (map_zero (B.act P)).symm

open scoped ZeroObject
lemma coind_zero (O : Functions T) [ClosedOps O] : IsZero (coind O 0).F := by
  rw [IsZero.iff_id_eq_zero]
  have h := ev_lift (A := coind O 0) (J := 0) (𝟙 _) (by intro U P p s; rfl)
  rw [(isZero_zero _).eq_of_tgt (𝟙 _ ≫ ev O 0) 0,lift_zero] at h
  exact h.symm

structure Step (O : Functions T) where
  src : DModule O
  tgt : DModule O
  f : src.F ⟶ tgt.F
  lin : LinearOverD (L := src) (N := tgt) f
  injective : DInjective tgt

namespace Step

def start (A : DModule O) : Step O where
  src := A
  tgt := coind O (Injective.under A.F)
  f := lift A (Injective.ι A.F)
  lin := liftD _ _
  injective := inj _ _

variable (S : Step O)

def advance : Step O where
  src := S.tgt
  tgt := coind O (Injective.under (cokernel S.f))
  f := lift S.tgt (cokernel.π S.f ≫ Injective.ι _)
  lin := liftD _ _
  injective := inj _ _

lemma sq : S.f ≫ S.advance.f = 0 := by
  change S.f ≫ lift S.tgt (cokernel.π S.f ≫ Injective.ι _) = 0
  rw [pre_lift _ S.lin,cokernel.condition_assoc,zero_comp,lift_zero]

/-- Evaluation recovers the original embedding of the cokernel, hence the
induced map from the cokernel is monic even after forgetting the D-action. -/
lemma exact : (ShortComplex.mk S.f S.advance.f S.sq).Exact := by
  let q := cokernel.desc S.f S.advance.f S.sq
  have e : q ≫ ev O (Injective.under (cokernel S.f)) = Injective.ι _ := by
    apply (cancel_epi (cokernel.π S.f)).mp
    rw [← Category.assoc,cokernel.π_desc]
    exact lift_ev S.tgt _
  have : Mono q := mono_of_mono_fac e
  let φ : ShortComplex.mk S.f (cokernel.π S.f) (by simp) ⟶
      ShortComplex.mk S.f S.advance.f S.sq :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := q
      comm₂₃ := by dsimp [q]; simp }
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ]
  exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

end Step

variable (A : DModule O)
def steps : ℕ → Step O
  | 0 => Step.start A
  | n+1 => (steps n).advance

def terms : ℤ → DModule O
  | .ofNat n => (steps A n).tgt
  | .negSucc _ => coind O 0

def d : ∀ i : ℤ, (terms A i).F ⟶ (terms A (i+1)).F
  | .ofNat n => (steps A n).advance.f
  | .negSucc _ => 0

lemma square : ∀ i : ℤ, d A i ≫ d A (i+1) = 0
  | .ofNat n => (steps A n).advance.sq
  | .negSucc _ => zero_comp

def complex : CochainComplex (Sh T) ℤ :=
  CochainComplex.of (fun i => (terms A i).F) (d A) (square A)

lemma diff (i : ℤ) : (complex A).d i (i+1) = d A i :=
  CochainComplex.of_d (fun j => (terms A j).F) (d A) i

lemma neg (i : ℤ) (h : i < 0) : IsZero ((complex A).X i) := by
  cases i with
  | ofNat n => exact False.elim ((Int.natCast_nonneg n).not_gt h)
  | negSucc n => exact coind_zero O

def first : A.F ⟶ (complex A).X 0 := (Step.start A).f

lemma first_sq : first A ≫ (complex A).d 0 (0+1) = 0 := by
  rw [diff]
  exact (Step.start A).sq

lemma first_exact : (ShortComplex.mk (first A) _ (first_sq A)).Exact := by
  simp only [diff]
  exact (Step.start A).exact

instance first_mono : Mono (first A) :=
  mono_of_mono_fac (lift_ev A (Injective.ι A.F))

open HomologicalComplex

def aug : (CochainComplex.singleFunctor (Sh T) 0).obj A.F ⟶ complex A :=
  mkHomFromSingle (first A) (by
    intro k hk
    change 0 + 1 = k at hk
    subst k
    exact first_sq A)

lemma aug_zero : (aug A).f 0 =
    (singleObjXSelf (ComplexShape.up ℤ) 0 A.F).hom ≫ first A :=
  mkHomFromSingle_f _ _


lemma exactPos (n : ℕ) : (complex A).ExactAt (Int.ofNat n + 1) := by
  let i := Int.ofNat n
  rw [exactAt_iff' _ i (i+1) (i+1+1) (by simp) (by simp)]
  change (ShortComplex.mk ((complex A).d i (i+1)) ((complex A).d (i+1) (i+1+1))
    ((complex A).d_comp_d _ _ _)).Exact
  simp only [diff]
  exact (steps A n).advance.exact

lemma quasiZero : QuasiIsoAt (aug A) 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 (0+1) (by simp) (by simp),
    ShortComplex.quasiIso_iff_of_zeros]
  · simp only [shortComplexFunctor'_map_τ₂, shortComplexFunctor'_obj_g, aug_zero]
    refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
      ⟨first_exact A,first_mono A⟩
    exact ShortComplex.isoMk (singleObjXSelf (ComplexShape.up ℤ) 0 A.F)
      (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  · rfl
  · rfl
  · exact (neg A (-1) (by decide)).eq_of_src _ _

lemma quasi : QuasiIso (aug A) := by
  constructor
  intro i
  by_cases e : i = 0
  · subst i
    exact quasiZero A
  rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ i e)]
  cases i with
  | negSucc n => exact ExactAt.of_isZero (neg A _ (Int.negSucc_lt_zero n))
  | ofNat n =>
    cases n with
    | zero => exact False.elim (e rfl)
    | succ n => exact exactPos A n

def resolution : Resolution A where
  I := complex A
  term := terms A
  iso i := Iso.refl _
  inj i := by
    cases i with
    | ofNat n => exact (steps A n).injective
    | negSucc n => exact inj O 0
  nonneg := neg A
  linear i j := by
    simp only [Iso.refl_inv,Iso.refl_hom,Category.comp_id]
    by_cases e : i+1 = j
    · subst j
      rw [diff]
      cases i with
      | ofNat n => exact (steps A n).advance.lin
      | negSucc n => exact zeroD _ _
    · rw [(complex A).shape i j e]
      exact zeroD _ _
  aug := aug A
  exact := quasi A
  augLinear := by
    rw [aug_zero]
    simp only [Iso.refl_hom,Category.comp_id,Iso.inv_hom_id_assoc]
    exact (Step.start A).lin

end GeoVolumeTwo.SpencerInjectives

namespace GeoVolumeTwo.SpencerInjectives

theorem existence {T : TopCat.{0}} (O : Functions T)
    (ha : ∀ {U : Opens T} (P Q : Operator O U), DifferentialOperator P →
      DifferentialOperator Q → DifferentialOperator (P + Q))
    (hm : ∀ {U : Opens T} (P Q : Operator O U), DifferentialOperator P →
      DifferentialOperator Q → DifferentialOperator (P * Q))
    (hr : ∀ {U V : Opens T} (h : V ≤ U) (P : Operator O U),
      DifferentialOperator P → DifferentialOperator (cut h P))
    (hf : ∀ {U : Opens T} (f : Sec O.F U), DifferentialOperator (times O f))
    (M : DModule O) : Nonempty (Resolution M) := by
  letI : ClosedOps O := ⟨@fun _ P Q => ha P Q,@fun _ P Q => hm P Q,
    @fun _ _ h P => hr h P,hf⟩
  exact ⟨resolution M⟩

end GeoVolumeTwo.SpencerInjectives

