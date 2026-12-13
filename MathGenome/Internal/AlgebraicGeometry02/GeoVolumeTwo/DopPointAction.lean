import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointAction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointScalars

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPointAction
open Analytification GeoVolumeTwo.Differential AnalyticD Spencer DopPointFields DopPointScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Space} [Fact (good X)] {B : AnalyticFunctor} {H : Functions (An X)}
  {p : Points X} {r : RegularMap X B H} {M : LeftModule X}
  {U Y : X.left.Opens} {V W : Opens (An X)} {n : ℕ}
  {P : Op X U} {Q : Operator H V}

local instance fibreMod (M : LeftModule X) : Module ℂ (Fibre M) :=
  Module.compHom (Fibre M) (DOP01.scalar X ⊤)

variable (D : Data p r M)

def mu (w : p ∈ V) : Sec H.F V →ₗ[ℂ] Module.End ℂ (Fibre M) where
  toFun f :=
    { toFun := actF D w f
      map_add' := actPlus D w f
      map_smul' := by
        intro c s
        change actF D w f (c • s) = c • actF D w f s
        rw [← actConst D w c s,← actMul,mulComm,actMul,actConst] }
  map_add' f g := LinearMap.ext (actAdd D w f g)
  map_smul' c f := LinearMap.ext (actScale D w c f)

lemma muMul (w : p ∈ V) (f g : Sec H.F V) :
    mu D w (H.mul f g) = mu D w f * mu D w g :=
  LinearMap.ext (actMul D w f g)

lemma muRes (i : W ≤ V) (w : p ∈ W) (f : Sec H.F V) :
    mu D w (restrict H.F i f) = mu D (i w) f :=
  LinearMap.ext (actRes D i w f)

def transOp (u : underlying p ∈ U) (P : Op X U) : AddMonoid.End (Fibre M) :=
  AddMonoidHom.mk' (fun s => liftSec D u (M.act P (atU M U s))) (by
    intro s t
    unfold atU
    rw [rad,map_add,lift_add])

lemma transAt (u : underlying p ∈ U) (P : Op X U) (s : Fibre M) :
    atU M U (transOp D u P s) = M.act P (atU M U s) := lift_spec D u _

lemma transSub (u : underlying p ∈ U) (i : Y ≤ U) (_y : underlying p ∈ Y)
    (a : AlgebraicField P) (s : Fibre M) :
    atU M Y (transOp D u P s) = M.act (res i P) (atU M Y s) := by
  have e (t : Fibre M) : rest M i (atU M U t) = atU M Y t := rr _ _ _
  rw [← e,transAt,← e s]
  exact M.natural i P (fieldD a) _

lemma muReg (w : p ∈ V) (h : Above X V U) (x : Γ(X.left,U)) (s : Fibre M) :
    atU M U (mu D w (r.pull h x) s) = x • atU M U s := actReg D w h x s

lemma kill {k : ℕ} {f : Sec H.F V} (w : p ∈ V) (e : Small p r k f)
    {s : Fibre M} (b : Bound p r M k s) : mu D w f s = 0 := by
  have a : Approx p r M k f (fun _ => 0) :=
    ⟨⊤,V,le_rfl,topAbove X V,w,0,by rw [Internal.res_id,pullZero,sub_zero]; exact e,
      fun t => by unfold atU; rw [rz,zero_smul]⟩
  exact calcAct D w a b

lemma transReg {h : Above X V U} (e : ExtendsField r h P Q)
    (w : p ∈ V) (f : Sec H.F V) (s : Fibre M)
    (y : underlying p ∈ Y) (i : Y ≤ U) (k : Above X V Y) (x : Γ(X.left,Y))
    (eq : f = r.pull k x) :
    transOp D (h ⟨p,w⟩) P (mu D w f s) =
    mu D w (Q ⟨V,le_refl V⟩ f) s + mu D w f (transOp D (h ⟨p,w⟩) P s) := by
  subst f
  apply (D.bij (show Y ≤ ⊤ from le_top) y).1
  have ad (a b : Fibre M) : atU M Y (a+b) = atU M Y a + atU M Y b := rad _ _ _
  change atU M Y _ = atU M Y _
  rw [ad,transSub D _ i y e.1,muReg,e.2.2 Y V i le_rfl k,muReg,muReg,
    transSub D _ i y e.1]
  exact algLeib M (fieldRes e.1 i) x _

lemma transLeib {h : Above X V U} (e : ExtendsField r h P Q)
    (w : p ∈ V) (f : Sec H.F V) (s : Fibre M) :
    transOp D (h ⟨p,w⟩) P (mu D w f s) =
    mu D w (Q ⟨V,le_refl V⟩ f) s + mu D w f (transOp D (h ⟨p,w⟩) P s) := by
  let t := transOp D (h ⟨p,w⟩) P s
  obtain ⟨a,ha⟩ := D.finite s
  obtain ⟨b,hb⟩ := D.finite t
  let m := max a b
  obtain ⟨A,C,j,l,c,z,hz⟩ := approximate D.hol D.dense r w f (m+1)
  have k : Above X C (U ⊓ A) := fun v => ⟨down h j v,l v⟩
  let g := r.pull l z
  have same (u : Fibre M) (hu : Bound p r M m u) :
      mu D w f u = mu D c g u := by
    have d := kill D c (hz.mono (Nat.le_succ m)) hu
    rw [map_sub,LinearMap.sub_apply,muRes] at d
    exact sub_eq_zero.mp d
  have der : mu D w (Q ⟨V,le_refl V⟩ f) s = mu D c (Q ⟨C,j⟩ g) s := by
    have d := kill D c (hz.deriv (fieldCut e.2.1 j)) (ha.mono (le_max_left a b))
    change mu D c (Q ⟨C,j⟩ (restrict H.F j f - g)) s = 0 at d
    rw [map_sub,← e.2.1.1 V le_rfl C j,map_sub,LinearMap.sub_apply,muRes] at d
    exact sub_eq_zero.mp d
  rw [same s (ha.mono (le_max_left ..)),der,same t (hb.mono (le_max_right ..))]
  exact transReg D (extendsSub e le_rfl j (down h j)) c g s (k ⟨p,c⟩) inf_le_left k _
    (pullSame r l k inf_le_right z)

def partialOp {h : Above X V U} (e : ExtendsField r h P Q) (w : p ∈ V) :
    Module.End ℂ (Fibre M) where
  toFun := transOp D (h ⟨p,w⟩) P
  map_add' := map_add _
  map_smul' := by
    intro c s
    have z : Q ⟨V,le_refl V⟩ (H.one V) = 0 := by
      have v := vectorComm e.2.1 (le_refl V) (H.one V)
      rw [Coordinates.timesUnit,mul_one,one_mul,sub_self] at v
      apply HolExtension.timesInj
      rw [Coordinates.timesZero,← v]
    have sc (u : Fibre M) : mu D w (c • H.one V) u = c • u := actConst D w c u
    have v := transLeib D e w (c • H.one V) s
    rw [sc,map_smul (Q ⟨V,le_refl V⟩),z,smul_zero,map_zero,LinearMap.zero_apply,zero_add,sc] at v
    exact v


structure FrameAt (n : ℕ) (p : Points X) (r : RegularMap X B H) where
  A : X.left.Opens
  C : Opens (An X)
  c : p ∈ C
  h : Above X C A
  x : Fin n → Γ(X.left,A)
  d : Fin n → Op X A
  b : Fin n → Operator H C
  fr : DOP01.frame d
  sub : ∀ Y (i : Y ≤ A), DOP01.frame (fun j => res i (d j))
  ext : ∀ i, ExtendsField r h (d i) (b i)
  chart : Coordinates.Chart (fun i => r.pull h (x i)) b

variable (F : FrameAt n p r)

def T (i : Fin n) := partialOp D (F.ext i) F.c

lemma Tcomm (i j : Fin n) : T D F i * T D F j = T D F j * T D F i := by
  apply LinearMap.ext
  intro s
  let u := F.h ⟨p,F.c⟩
  apply (D.bij (show F.A ≤ ⊤ from le_top) u).1
  change atU M F.A (transOp D u (F.d i) (transOp D u (F.d j) s)) =
    atU M F.A (transOp D u (F.d j) (transOp D u (F.d i) s))
  have a := fieldD (F.ext i).1
  have b := fieldD (F.ext j).1
  rw [transAt,transAt,transAt,transAt,← endMul,← endMul,← M.comp _ _ a b,
    ← M.comp _ _ b a,(F.fr.2.1 i j).eq]

lemma Tleib (w : p ∈ V) (j : V ≤ F.C) (i : Fin n) (g : Sec H.F V) :
    T D F i * mu D w g =
    mu D w (F.b i ⟨V,j⟩ g) + mu D w g * T D F i :=
  LinearMap.ext fun s => transLeib D (extendsSub (F.ext i) le_rfl j (down F.h j)) w g s

def coord (j : V ≤ F.C) (i : Fin n) := restrict H.F j (r.pull F.h (F.x i))

def localOp (w : p ∈ V) (j : V ≤ F.C) (Q : Operator H V) :=
  ∑ i, mu D w (Q ⟨V,le_refl V⟩ (coord F j i)) * T D F i

lemma localRes (w : p ∈ W) (j : V ≤ F.C) (k : W ≤ V) (q : VectorField Q) :
    localOp D F w (k.trans j) (cut k Q) = localOp D F (k w) j Q := by
  unfold localOp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← muRes D k w,q.1]
  unfold coord
  rw [Internal.res_res]
  rfl

lemma localAdd (w : p ∈ V) (j : V ≤ F.C) (Q R : Operator H V) :
    localOp D F w j (Q+R) = localOp D F w j Q + localOp D F w j R := by
  simp only [localOp,Pi.add_apply,LinearMap.add_apply,map_add,add_mul,Finset.sum_add_distrib]

lemma localScale (w : p ∈ V) (j : V ≤ F.C) (Q : Operator H V) (g : Sec H.F V) :
    localOp D F w j (times H g * Q) = mu D w g * localOp D F w j Q := by
  unfold localOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mu D w (H.mul (restrict H.F (le_refl V) g) _) * _ = _
  rw [Internal.res_id,muMul,mul_assoc]

lemma expand (w : p ∈ V) (j : V ≤ F.C) (q : VectorField Q) (g : Sec H.F V) :
    mu D w (Q ⟨V,le_refl V⟩ g) =
    ∑ i, mu D w (Q ⟨V,le_refl V⟩ (coord F j i)) * mu D w (F.b i ⟨V,j⟩ g) := by
  have e := HolExtension.vecExpand (inducedAn (structureSheaf H)) (F.chart.sub j) q
  conv => lhs; rw [e,Finset.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mu D w (H.mul (restrict H.F (le_refl V) (Q ⟨V,le_refl V⟩ (coord F j i)))
    (F.b i ⟨V,j⟩ g)) = _
  rw [Internal.res_id,muMul]

lemma muComm (w : p ∈ V) (f g : Sec H.F V) :
    mu D w f * mu D w g = mu D w g * mu D w f := by
  rw [← muMul,mulComm,muMul]

lemma localLeib (w : p ∈ V) (j : V ≤ F.C) (q : VectorField Q) (g : Sec H.F V) :
    localOp D F w j Q * mu D w g =
      mu D w (Q ⟨V,le_refl V⟩ g) + mu D w g * localOp D F w j Q := by
  rw [expand D F w j q]
  unfold localOp
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,Tleib D F w j,mul_add,← mul_assoc _ (mu D w g),muComm D w _ g,mul_assoc]

lemma localProd (w : p ∈ V) (j : V ≤ F.C) (q : VectorField Q) (R : Operator H V) :
    localOp D F w j Q * localOp D F w j R =
    (∑ i, mu D w (Q ⟨V,le_refl V⟩ (R ⟨V,le_refl V⟩ (coord F j i))) * T D F i) +
    ∑ i, mu D w (R ⟨V,le_refl V⟩ (coord F j i)) * localOp D F w j Q * T D F i := by
  conv => lhs; rhs; unfold localOp
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,localLeib D F w j q,add_mul]

lemma localFlat (w : p ∈ V) (j : V ≤ F.C) {R : Operator H V} (q : VectorField Q)
    (a : VectorField R) :
    localOp D F w j Q * localOp D F w j R - localOp D F w j R * localOp D F w j Q =
    localOp D F w j (Q*R-R*Q) := by
  rw [localProd D F w j q,localProd D F w j a]
  let aux (P S : Operator H V) :=
    ∑ i, mu D w (S ⟨V,le_refl V⟩ (coord F j i)) * localOp D F w j P * T D F i
  have eq : aux Q R = aux R Q := by
    simp only [aux,localOp,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_assoc]
    rw [← mul_assoc,muComm,mul_assoc,Tcomm D F i k]
  change _ + aux Q R - (_ + aux R Q) = _
  rw [eq,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,← map_sub]
  rfl


/-- Evaluate on the intersection with the fixed chart at the support. -/
def onFibre (w : p ∈ V) (Q : Operator H V) :=
  localOp D F (V := V ⊓ F.C) ⟨w,F.c⟩ inf_le_right (cut inf_le_left Q)

lemma onSub (w : p ∈ W) (i : W ≤ V) (j : W ≤ F.C) (q : VectorField Q) :
    onFibre D F (i w) Q = localOp D F w j (cut i Q) :=
  (localRes D F w (show V ⊓ F.C ≤ F.C from inf_le_right) (le_inf i j)
    (fieldCut q inf_le_left)).symm

def onSky (Q : Operator H V) : Module.End ℂ (Sky p M V) where
  toFun s w := onFibre D F w.down Q (s w)
  map_add' s t := funext fun w => map_add (onFibre D F w.down Q) (s w) (t w)
  map_smul' c s := funext fun w => map_smul (onFibre D F w.down Q) c (s w)

open scoped Classical in
def conn : Connection (moduleAn D) where
  nabla := fun Q => if VectorField Q then onSky D F Q else 0
  outside _ e := ite_eq_right e
  add := by
    intro V Q R q a
    rw [ite_eq_left q,ite_eq_left a,ite_eq_left (HolExtension.vecAdd q a)]
    apply LinearMap.ext
    intro s
    funext w
    exact DFunLike.congr_fun (localAdd D F (V := V ⊓ F.C) ⟨w.down,F.c⟩ inf_le_right
      (cut inf_le_left Q) (cut inf_le_left R)) (s w)
  scalar := by
    intro V Q f q
    rw [ite_eq_left q,ite_eq_left (vectorScale q f)]
    apply LinearMap.ext
    intro s
    funext w
    let i : V ⊓ F.C ≤ V := inf_le_left
    have a : p ∈ V ⊓ F.C := ⟨w.down,F.c⟩
    change localOp D F a inf_le_right (cut i (times H f * Q)) (s w) =
      mu D w.down f (onFibre D F w.down Q (s w))
    have eq : cut i (times H f * Q) = times H (restrict H.F i f) * cut i Q :=
      congrArg (· * cut i Q) (Coordinates.cutTimes i f)
    rw [eq,localScale,muRes]
    rfl
  leibniz := by
    intro V Q f q s
    rw [ite_eq_left q]
    funext w
    let i : V ⊓ F.C ≤ V := inf_le_left
    have a : p ∈ V ⊓ F.C := ⟨w.down,F.c⟩
    have e := localLeib D F a inf_le_right (fieldCut q i) (restrict H.F i f)
    have eq : cut i Q ⟨V ⊓ F.C,le_refl (V ⊓ F.C)⟩ (restrict H.F i f) =
        restrict H.F i (Q ⟨V,le_refl V⟩ f) := (q.1 _ le_rfl _ i f).symm
    rw [eq,muRes,muRes] at e
    exact DFunLike.congr_fun e (s w)
  natural := by
    intro V W i Q q s
    rw [ite_eq_left q,ite_eq_left (fieldCut q i)]
    funext w
    let j : W ⊓ F.C ≤ W := inf_le_left
    exact DFunLike.congr_fun (onSub D F (show p ∈ W ⊓ F.C from ⟨w.down,F.c⟩)
      (j.trans i) inf_le_right q) (s ⟨i w.down⟩)

lemma connField (q : VectorField Q) : (conn D F).nabla Q = onSky D F Q := by
  simp only [conn,ite_eq_left q]

lemma flatConn : Flat (conn D F) := by
  intro V Q R q a
  rw [connField D F q,connField D F a,connField D F (vectorBracket q a)]
  apply LinearMap.ext
  intro s
  funext w
  let i : V ⊓ F.C ≤ V := inf_le_left
  exact DFunLike.congr_fun (localFlat D F (show p ∈ V ⊓ F.C from ⟨w.down,F.c⟩)
    inf_le_right (fieldCut q i) (fieldCut a i)) (s w)


omit [Fact (good X)] in
lemma actSum (L : LeftModule X) (s : Finset (Fin n)) (v : Fin n → Op X U)
    (a : ∀ i, v i ∈ operators X U) (t : Sections L U) :
    (∑ i ∈ s, v i) ∈ operators X U ∧ L.act (∑ i ∈ s, v i) t = ∑ i ∈ s, L.act (v i) t := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨fieldD Extension.zeroField,Alg.actionZero L t⟩
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,L.add _ _ (a i) ih.1,endAdd,ih.2]
    exact ⟨(sumD (a i) ih.1).1,rfl⟩

lemma coeffEq {h : Above X V U} (e : ExtendsField r h P Q)
    (i : U ≤ F.A) (j : V ≤ F.C) (f : Fin n → Γ(X.left,U))
    (a : P = ∑ k, mult (f k) * res i (F.d k)) :
    (fun k => Q ⟨V,le_refl V⟩ (coord F j k)) = fun k => r.pull h (f k) := by
  have ex := extendsSum (fun k => extendsSub (F.ext k) i j h) e.1 f a
  have chart := F.chart.sub j
  have eq : Q = ∑ k, times H (r.pull h (f k)) * cut j (F.b k) := by
    apply HolExtension.vecEqual chart e.2.1 ex.2.1
    intro k
    rw [pullRes r F.h h i j]
    exact (vectorComm e.2.1 le_rfl _).trans
      ((congrArg (times H) ((e.2.2 _ V le_rfl le_rfl h _).trans
        (ex.2.2 _ V le_rfl le_rfl h _).symm)).trans (vectorComm ex.2.1 le_rfl _).symm)
  exact (Coordinates.frame chart Q e.2.1).unique
    (HolExtension.vecExpand (inducedAn (structureSheaf H)) chart e.2.1) eq

omit [Fact (good X)] in
lemma atSum (L : LeftModule X) (v : Fin n → Fibre L) :
    atU L U (∑ i, v i) = ∑ i, atU L U (v i) :=
  map_sum (AddMonoidHom.mk' (atU L U) (rad _)) v _

lemma matchLocal {h : Above X V U} (e : ExtendsField r h P Q)
    (w : p ∈ V) (i : U ≤ F.A) (j : V ≤ F.C) (s : Fibre M) :
    atU M U (localOp D F w j Q s) = M.act P (atU M U s) := by
  obtain ⟨f,a,_⟩ := (F.sub U i).2.2 P (tanAlg e.1)
  have cf := congrFun (coeffEq F e i j f a)
  have valid (k : Fin n) := fieldD (fieldRes (F.ext k).1 i)
  unfold localOp
  rw [LinearMap.sum_apply,atSum]
  conv => rhs; rw [a,(actSum M _ _ (fun k => prodD (multD (f k)) (valid k)) _).2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ct : Q ⟨V,le_refl V⟩ (coord F j k) = r.pull h (f k) := cf k
  rw [Module.End.mul_apply,ct,muReg,M.comp _ _ (multD _) (valid k),endMul,M.functions]
  exact congrArg (fun t : Sections M U => f k • t)
    (transSub D (F.h ⟨p,F.c⟩) i (h ⟨p,w⟩) (F.ext k).1 s)

lemma matchFibre {h : Above X V U} (e : ExtendsField r h P Q)
    (w : p ∈ V) (s : Fibre M) :
    atU M U (onFibre D F w Q s) = M.act P (atU M U s) := by
  let i : U ⊓ F.A ≤ U := inf_le_left
  let j : V ⊓ F.C ≤ V := inf_le_left
  have a : p ∈ V ⊓ F.C := ⟨w,F.c⟩
  have k : Above X (V ⊓ F.C) (U ⊓ F.A) :=
    fun z => ⟨h ⟨z.val,z.property.1⟩,F.h ⟨z.val,z.property.2⟩⟩
  apply (D.bij i (k ⟨p,a⟩)).1
  have eq (t : Fibre M) : rest M i (atU M U t) = atU M (U ⊓ F.A) t := rr _ _ _
  rw [eq,show rest M i (M.act P (atU M U s)) =
    M.act (res i P) (rest M i (atU M U s)) from M.natural i P (fieldD e.1) _,eq]
  exact matchLocal D F (extendsSub e i j k) a inf_le_right inf_le_right s

lemma matchPull {h : Above X V U} (e : ExtendsField r h P Q) (s : Sections M U) :
    (conn D F).nabla Q ((compareAn D).pull h s) = (compareAn D).pull h (M.act P s) := by
  rw [connField D F e.2.1]
  funext w
  let y := h ⟨p,w.down⟩
  apply (D.bij (show U ≤ ⊤ from le_top) y).1
  change atU M U (onFibre D F w.down Q (liftSec D y s)) = atU M U (liftSec D y (M.act P s))
  rw [matchFibre D F e,lift_spec,lift_spec]

theorem existsAction : existsActionType := by
  intro X inst n B H hs hn ho p M hc hi hoff bij gen hd _kernel
  obtain ⟨r⟩ := regularExists ho
  obtain ⟨ext,frames⟩ := fields hs hn ho r
  obtain ⟨v,hv⟩ := gen
  have d : Data p r M :=
    ⟨bij,hoff,hc,hi,ho,hd,fun s =>
      bounded hs ext bij v (fun U hu => (hv U hu).1) s ((hv ⊤ trivial).2 s)⟩
  obtain ⟨A,_,C,c,h,x,l,b,fr,sub,_,e,ch⟩ := frames p
  let F : FrameAt n p r := ⟨A,C,c,h,x,l,b,fr,sub,e,frameChart.mp ch⟩
  let atlas := Coordinates.hasCharts hs ho
  let N := HolExtension.extend (conn d F) atlas (flatConn d F)
  refine ⟨N,hn,hs,B,ho,r,compareAn d,universal d,ext,?_⟩
  intro U V k P Q a g s
  have eq : (conn d F).nabla Q = N.act Q :=
    HolExtension.extendSpec (conn d F) atlas (flatConn d F) Q a.2.1
  rw [← eq]
  exact ((conn d F).leibniz Q g a.2.1 ((compareAn d).pull k s)).trans
    (congrArg (fun t => _ + (moduleAn d).mul g t) (matchPull d F a s))

end GeoVolumeTwo.DopPointAction

