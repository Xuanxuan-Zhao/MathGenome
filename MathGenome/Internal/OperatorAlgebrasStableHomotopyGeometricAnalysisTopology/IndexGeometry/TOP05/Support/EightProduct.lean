import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EightProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Antipodal

noncomputable section
namespace IndexGeometry.TOP05.EightProduct
open RealSpec RealGluingSpec RealGluing RealGluing.Sequence RealPencil
open AntipodalSpec Antipodal EightfoldSpec EightProductSpec
open scoped TensorProduct
universe u
set_option maxHeartbeats 1000000

variable {P Q : RealSpec.Pointed.{u}} {T U : RealSpec.Pointed.{0}}

def product (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0}) :
    KR0 P.action →+ KR0 T.action →+ KR0 (cart P T).action := by
  refine liftKR (fun E => multiply E T) ?_ ?_
  · intro E H e
    apply AddMonoidHom.ext
    apply onGenerators
    intro G
    rw [multiply_of,multiply_of]
    exact of_iso (pullIso (isoOfBijective (Products.tensorMap (Ops.ofIso e)
      (Ops.ident (secondBundle P G))) (fun p =>
        (TensorProduct.congr (e.e p.1) (LinearEquiv.refl ℂ (G.F p.2.2))).bijective))
      (Antipodal.graph P T))
  · intro E H
    apply AddMonoidHom.ext
    apply onGenerators
    intro G
    rw [AddMonoidHom.add_apply,multiply_of,multiply_of,multiply_of]
    exact (of_iso (pullIso (Products.distL E H (secondBundle P G)) (Antipodal.graph P T))).trans
      ((of_iso (pullSum _ _ (Antipodal.graph P T))).trans (of_sum _ _))

lemma product_of (E : RealBundle P.action) (G : RealBundle T.action) :
    product P T (ofBundle _ E) (ofBundle _ G) = ofBundle _ (cross E G) := by
  have h : product P T (ofBundle _ E) = multiply E T :=
    FreeAbelianGroup.lift_apply_of (fun H => multiply H T) E
  rw [h,multiply_of]

lemma product_right (i : Arrow T U) (x : KR0 P.action) (y : KR0 U.action) :
    pullKR (crossRight P i).toMap (product P U x y) =
      product P T x (pullKR i.toMap y) := by
  refine onGenerators ((pullKR (crossRight P i).toMap).comp (product P U x))
    ((product P T x).comp (pullKR i.toMap)) ?_ y
  intro G
  refine onGenerators ((pullKR (crossRight P i).toMap).comp ((product P U).flip (ofBundle _ G)))
    ((product P T).flip (pullKR i.toMap (ofBundle _ G))) ?_ x
  intro E
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,product_of]
  exact of_iso (cross_pull E G i)

private lemma cast_left (E : RealBundle Q.action) (G : RealBundle T.action)
    (x y : Q.base) (h : y = Q.action.act x) (z : T.base) (v : E.F x ⊗[ℂ] G.F z) :
    ((Prod.ext h (rfl : T.action.act z = T.action.act z) :
      (y,T.action.act z) = (Q.action.act x,T.action.act z)).symm ▸
      TensorProduct.map (E.lift x) (G.lift z) :
        (E.F x ⊗[ℂ] G.F z) →ₛₗ[starRingEnd ℂ]
        (E.F (y,T.action.act z).1 ⊗[ℂ] G.F (y,T.action.act z).2)) v =
    TensorProduct.map ((h.symm ▸ E.lift x) : E.F x →ₛₗ[starRingEnd ℂ] E.F y) (G.lift z) v := by
  subst y
  rfl

def cross_pull_left (E : RealBundle Q.action) (G : RealBundle T.action) (i : Arrow P Q) :
    Iso (pull (cross E G) (crossLeft T i).toMap) (cross (pull E i.toMap) G) where
  e _ := LinearEquiv.refl _ _
  intertwine p v := cast_left E G (i.f p.1) _ (i.eqv p.1) p.2 v
  continuous := (cross (pull E i.toMap) G).changeChart
  inverse := (cross (pull E i.toMap) G).changeChart

lemma product_left (i : Arrow P Q) (x : KR0 Q.action) (y : KR0 T.action) :
    pullKR (crossLeft T i).toMap (product Q T x y) =
      product P T (pullKR i.toMap x) y := by
  refine onGenerators ((pullKR (crossLeft T i).toMap).comp (product Q T x))
    (product P T (pullKR i.toMap x)) ?_ y
  intro G
  refine onGenerators ((pullKR (crossLeft T i).toMap).comp ((product Q T).flip (ofBundle _ G)))
    (((product P T).flip (ofBundle _ G)).comp (pullKR i.toMap)) ?_ x
  intro E
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,product_of]
  exact of_iso (cross_pull_left E G i)

lemma product_assoc (x : KR0 P.action) (y : KR0 T.action) (z : KR0 U.action) :
    product (cart P T) U (product P T x y) z =
      pullKR (associate P T U).toMap (product P (cart T U) x (product T U y z)) := by
  let a := pullKR (associate P T U).toMap
  refine onGenerators (product (cart P T) U (product P T x y))
    (a.comp ((product P (cart T U) x).comp (product T U y))) ?_ z
  intro J
  refine onGenerators (((product (cart P T) U).flip (ofBundle _ J)).comp (product P T x))
    (a.comp ((product P (cart T U) x).comp ((product T U).flip (ofBundle _ J)))) ?_ y
  intro G
  refine onGenerators (((product (cart P T) U).flip (ofBundle _ J)).comp
      ((product P T).flip (ofBundle _ G)))
    (a.comp ((product P (cart T U)).flip (product T U (ofBundle _ G) (ofBundle _ J)))) ?_ x
  intro E
  simp only [a,AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,product_of]
  exact of_iso (assoc_iso E G J)

def center (P : RealSpec.Pointed.{u}) : Arrow P P :=
  ⟨⟨ContinuousMap.const _ P.base.point,fun _ => P.fixed.symm⟩,rfl⟩

def horizontal (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0}) : Arrow P (axis P T) :=
  ⟨⟨⟨fun x => ⟨(x,T.base.point),Or.inr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩,
    fun _ => Subtype.ext (Prod.ext rfl T.fixed.symm)⟩,rfl⟩

lemma detect (hp : Good P) (ht : Good T) :
    Function.Injective (fun z : reduced (smashSpace P T) => pullKR (dropAxes P T).toMap z.val) := by
  intro x y e
  apply drop_inj hp ht 0
  apply Subtype.ext
  change (back (goodSmash hp ht) (dropAxes P T) x).val =
    (back (goodSmash hp ht) (dropAxes P T) y).val
  rw [back_val (cartGood hp ht),back_val (cartGood hp ht)]
  exact e

open IndexGeometry.TOP05.Balanced (res val_res res_id res_comp)

private lemma restrict_zero {X Y : RealSpec.Pointed.{u}} (hy : Good Y)
    (i : Arrow X Y) (f : Arrow Y Y) (h : ∀ x, f.f (i.f x) = i.f x)
    (w : KR0 Y.action) (hw : pullKR f.toMap w = 0) : pullKR i.toMap w = 0 := by
  obtain ⟨cy,ty⟩ := hy
  rw [← pull_comp i.toMap f.toMap i.toMap h,hw,map_zero]

lemma descend (hp : Good P) (ht : Good T) (x : reduced P) (y : reduced T) :
    ∃ z : reduced (smashSpace P T),
      pullKR (dropAxes P T).toMap z.val = product P T x.val y.val := by
  have hc := cartGood hp ht
  obtain ⟨cc,tc⟩ := hc
  obtain ⟨cs,ts⟩ := goodSmash hp ht
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨ct,tt⟩ := ht
  have ax : IsClosed (axes P T) := (isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)
  let : CompactSpace (axis P T).base := isCompact_iff_compactSpace.mp ax.isCompact
  let : T2Space (axis P T).base := inferInstanceAs (T2Space (axes P T))
  let : CompactSpace (upSpace.{u} T).base := inferInstanceAs (CompactSpace (ULift.{u} T.base))
  let : T2Space (upSpace.{u} T).base := inferInstanceAs (T2Space (ULift.{u} T.base))
  let w := product P T x.val y.val
  let i := axisInc P T
  let j := vertical P T
  let k := horizontal P T
  let q := comp (pr₁ P T) i
  have hj : pullKR (comp i j).toMap w = 0 := by
    apply restrict_zero ⟨cc,tc⟩ _ (crossLeft T (center P)) (fun _ => rfl)
    unfold w
    rw [product_left,pull_const (R := P) _ (fun _ => rfl),map_zero]
    rfl
  have hk : pullKR (comp i k).toMap w = 0 := by
    apply restrict_zero ⟨cc,tc⟩ _ (crossRight P (center T)) (fun _ => rfl)
    unfold w
    rw [product_right,pull_const (R := T) _ (fun _ => rfl),map_zero]
  have hw : rankAt (cart P T).action (cart P T).base.point w = 0 := by
    have e := congrArg (rankAt P.action P.base.point) hk
    generalize w = b at e ⊢
    obtain ⟨E,n,rfl⟩ := normal b
    rw [map_sub,pulls,pulls,map_sub,rank_of,rank_of,map_zero] at e
    rw [map_sub,rank_of,rank_of]
    exact e
  let v : reduced (cart P T) := ⟨w,hw⟩
  have hz : res j (res i v) = 0 := by
    rw [res_comp j i (comp i j) (fun _ => rfl)]
    apply Subtype.ext
    rw [val_res]
    exact hj
  obtain ⟨a,ha⟩ := ((vertical_cof P T).absolute (induces j).choose_spec
    (induces q).choose_spec _).mp hz
  change res q a = res i v at ha
  have ha0 : a = 0 := by
    have e := congrArg (res k) ha
    rw [← res_comp i (pr₁ P T) q (fun _ => rfl),
      res_id k i (pr₁ P T) (fun _ => rfl),res_comp k i (comp i k) (fun _ => rfl)] at e
    rw [e]
    apply Subtype.ext
    rw [val_res]
    exact hk
  rw [ha0,map_zero] at ha
  obtain ⟨z,hz⟩ := ((drop_cof P T).absolute (induces i).choose_spec
    (induces (dropAxes P T)).choose_spec _).mp ha.symm
  exact ⟨z,(val_res _ z).symm.trans (congrArg Subtype.val hz)⟩

def action (hp : Good P) (ht : Good T) (y : reduced T) :
    reduced P →+ reduced (smashSpace P T) where
  toFun x := (descend hp ht x y).choose
  map_zero' := by
    apply detect hp ht
    dsimp only
    rw [(descend hp ht 0 y).choose_spec]
    change product P T 0 y.val = pullKR (dropAxes P T).toMap 0
    rw [map_zero,map_zero]
    rfl
  map_add' x x' := by
    apply detect hp ht
    dsimp only
    rw [(descend hp ht (x+x') y).choose_spec]
    change product P T (x.val + x'.val) y.val = pullKR (dropAxes P T).toMap
      ((descend hp ht x y).choose.val + (descend hp ht x' y).choose.val)
    rw [map_add,map_add,(descend hp ht x y).choose_spec,(descend hp ht x' y).choose_spec]
    rfl

lemma formula (hp : Good P) (ht : Good T) (y : reduced T) (x : reduced P) :
    pullKR (dropAxes P T).toMap (action hp ht y x).val = product P T x.val y.val :=
  (descend hp ht x y).choose_spec

lemma action_left (hp : Good P) (hq : Good Q) (ht : Good T) (i : Arrow P Q)
    (y : reduced T) (x : reduced Q) :
    action hp ht y (back hq i x) =
      back (goodSmash hq ht) (extend T i) (action hq ht y x) := by
  obtain ⟨cs,ts⟩ := goodSmash hq ht
  let f := Descent.compose (dropAxes Q T).toMap (crossLeft T i).toMap
  apply detect hp ht
  dsimp only
  rw [formula,back_val hp,back_val (goodSmash hp ht),
    pull_comp (dropAxes P T).toMap (extend T i).toMap f (fun _ => rfl),
    ← pull_comp (crossLeft T i).toMap (dropAxes Q T).toMap f (fun _ => rfl),
    formula,product_left]

lemma action_right (hp : Good P) (ht : Good T) (hu : Good U) (i : Arrow T U)
    (y : reduced U) (x : reduced P) :
    action hp ht (back hu i y) x =
      back (goodSmash hp hu) (tensorRight P i) (action hp hu y x) := by
  obtain ⟨cs,ts⟩ := goodSmash hp hu
  let f := Descent.compose (dropAxes P U).toMap (crossRight P i).toMap
  apply detect hp ht
  dsimp only
  rw [formula,back_val ht,back_val (goodSmash hp ht),
    pull_comp (dropAxes P T).toMap (tensorRight P i).toMap f (fun _ => rfl),
    ← pull_comp (crossRight P i).toMap (dropAxes P U).toMap f (fun _ => rfl),
    formula,product_right]

lemma goodD : Good D := ⟨inferInstanceAs (CompactSpace S8),inferInstanceAs (T2Space S8)⟩

lemma tensor_model (E : RealBundle P.action) (L : RealBundle D.action) :
    Tensor8 (P := P) E L (cross E L) := by
  refine ⟨fun _ _ => LinearEquiv.refl _ _,fun _ _ _ _ => TensorProduct.map_tmul _ _ _ _,?_⟩
  intro i j k v w
  exact (cross E L).changeChart (i,j) k (v ⊗ₜ[ℂ] w)

lemma acts_action (hp : Good P) (c : reduced D) : Acts c P (action hp goodD c) :=
  ⟨pullKR (collapse8 P),product P D,pulls _,
    fun E L => ⟨_,tensor_model E L,product_of E L⟩,detect hp goodD,formula hp goodD c⟩

theorem existence : EightProductSpec.existence.{u} :=
  fun c _ hp => ⟨_,acts_action hp c⟩

/-- The local continuity condition on pure tensors determines a bundle
isomorphism from the cartesian tensor bundle. -/
def tensorIso {E : RealBundle P.action} {L : RealBundle D.action}
    {G : RealBundle (cart8 P)}
    (h : Tensor8 (P := P) E L G) : Iso (cross E L) G := by
  let e := h.choose
  obtain ⟨hr,hc⟩ := h.choose_spec
  refine isoOfBijective ⟨fun p => (e p.1 p.2).toLinearMap,?_,?_⟩
    (fun p => (e p.1 p.2).bijective)
  · intro p v
    change E.F p.1 ⊗[ℂ] L.F p.2 at v
    change e _ _ (TensorProduct.map (E.lift p.1) (L.lift p.2) v) = G.lift p (e _ _ v)
    induction v using TensorProduct.inductionOn with
    | add _ _ a b =>
      rw [map_add,map_add,map_add,a,b]
      exact (map_add (G.lift p) _ _).symm
    | tmul a b => exact (hr _ _ a b).symm
  · intro i j v
    change E.F i.1 ⊗[ℂ] L.F i.2 at v
    induction v using TensorProduct.inductionOn with
    | add a b ha hb =>
      apply (ha.add hb).congr
      intro p _
      exact map_add ((G.get j p).comp ((e p.1 p.2).toLinearMap.comp
        ((cross E L).put i p))) a b
    | tmul a b => exact hc i.1 i.2 j a b

lemma eq_action (hp : Good P) {c : reduced D}
    {m : reduced P →+ reduced (smashSpace P D)} (h : Acts c P m) :
    m = action hp goodD c := by
  obtain ⟨r,t,hr,ht,inj,hm⟩ := h
  have er : r = pullKR (collapse8 P) :=
    AddMonoidHom.ext (onGenerators _ _ hr)
  have et : t = product P D := by
    apply AddMonoidHom.ext
    apply onGenerators
    intro E
    apply AddMonoidHom.ext
    apply onGenerators
    intro L
    obtain ⟨G,hG,v⟩ := ht E L
    exact v.trans ((of_iso (tensorIso hG)).symm.trans (product_of E L).symm)
  subst r t
  apply AddMonoidHom.ext
  intro x
  exact inj ((hm x).trans (formula hp goodD c x).symm)

theorem uniqueness : EightProductSpec.uniqueness.{u} :=
  fun _ _ hp _ _ hm hn => (eq_action hp hm).trans (eq_action hp hn).symm

theorem naturality : EightProductSpec.naturality.{u} := by
  intro c X Y hx hy i mX mY hmX hmY a b ha hb z
  rw [eq_action hx hmX,eq_action hy hmY,unique_pull hy ha (back_spec hy i),
    unique_pull (goodSmash hy goodD) hb (back_spec _ _)]
  exact action_left hx hy goodD i c z

end IndexGeometry.TOP05.EightProduct
