import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Koszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_6

/-!
The cube dimension is |q| throughout. All products below use an unsuspended
right factor. First we prove the formal identities for such products, then
reduce bijectivity to a single trivial line using a complement.

For that line, the map z ↦ z/(1-‖z‖) collapses the circle to infinity.
The two chart frames of the dual Hopf line give an explicit identification
of the pulled back relative triple with the Koszul triple. Thus the comparison
with Bott multiplication takes place in relative K theory, including for
input pairs with non-injective forgetful maps.
-/

noncomputable section
namespace IndexGeometry.TOP05.ThomIso
open ThomIsoSpec ProductSpec Products KoszulSpec Thom
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {e : Compare.{0}} {r : Pull.{0}} {m : Product.{0}}

structure Functorial (r : Pull.{0}) : Prop where
  add : ∀ P Q g h a b, r P Q g h (RelativeKSpec.add a b) = RelativeKSpec.add (r P Q g h a) (r P Q g h b)
  id : ∀ P x, r P P (ContinuousMap.id _) (fun _ i => i) x = x
  comp : ∀ P Q R f g h l x,
    r P Q f h (r Q R g l x) = r P R (g.comp f) (l.comp h) x

lemma pullEq {P Q : Pair.{0}} {f g : C(P.space,Q.space)} {h l}
    (a : ∀ x, f x = g x) (z : K Q) : r P Q f h z = r P Q g l z := by
  cases ContinuousMap.ext a
  rfl

lemma leftNat (L : Laws m r) (H : Functorial r)
    (P Q R : Pair.{0}) f h x z :
    m P R (r P Q f h x) z =
      r (prod P R) (prod Q R) (f.prodMap (ContinuousMap.id R.space))
        (fun _ i => Or.imp (fun j => h j) id i) (m Q R x z) := by
  have a := L.natural P R Q R f h (ContinuousMap.id _) (fun _ i => i) x z
  rwa [H.id] at a

lemma rightNat (L : Laws m r) (H : Functorial r)
    (P Q R : Pair.{0}) f h x z :
    m P Q x (r Q R f h z) =
      r (prod P Q) (prod P R) ((ContinuousMap.id P.space).prodMap f)
        (fun _ i => Or.imp id (fun j => h j) i) (m P R x z) := by
  have a := L.natural P Q P R (ContinuousMap.id _) (fun _ i => i) f h x z
  rwa [H.id] at a

lemma additive (L : Laws m r) (H : Functorial r)
    (C : ∀ P n, Comparison P n (e P n))
    (U V W : Pair.{0}) f l z q x y :
    act e r m U V W f l z q (x+y) =
    act e r m U V W f l z q x + act e r m U V W f l z q y := by
  apply (e W q.natAbs).injective
  unfold act
  rw [(C W _).1,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    (C U _).1,L.left,H.add]

variable {P Q : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
  {G : PlaneBundle ℂ Q.space} {k : G.Metric}

lemma commute (L : Laws m r) (H : Functorial r) (A : Data P E g) (B : Data Q G k)
    (f : C(P.space,Q.space)) (l : Set.MapsTo f P.sub Q.sub)
    (d : C(Disk E g,Disk G k)) (b : Set.MapsTo d (relative A).sub (relative B).sub)
    (s : Set.MapsTo d (spherePair A).sub (spherePair B).sub)
    (p : ∀ y, f (base E g y) = base G k (d y))
    (u : RelativeKSpec.mk A.model.rep =
      r (spherePair A) (spherePair B) d s (RelativeKSpec.mk B.model.rep)) (q : ℤ) x :
    thom A e r m q (Products.pull e r P Q q.natAbs f l x) =
      Products.pull e r (relative A) (relative B) q.natAbs d b (thom B e r m q x) := by
  unfold thom act Products.pull
  rw [u, Equiv.apply_symm_apply,Equiv.apply_symm_apply,L.natural,H.comp,H.comp]
  apply congrArg (e _ _).symm
  refine pullEq (r := r) ?_ _
  intro y
  exact congrArg (fun t => ((y.1,t),d y.2)) (p y.2)

lemma iterate (L : Laws m r) (H : Functorial r)
    {F : PlaneBundle ℂ P.space} {h : F.Metric} {j : (E.sum F).Metric}
    (A : Data P E g) (B : Data P F h) (C : Data P (E.sum F) j)
    (c : CompactSpace (ProductDisk E g F h))
    (D : Pair.{0}) (v : C(D.space,(prod (spherePair A) (spherePair B)).space))
    (hv : Set.MapsTo v D.sub (prod (spherePair A) (spherePair B)).sub)
    (w : C(D.space,Disk (E.sum F) j)) (hw : Set.MapsTo w D.sub (spherePair C).sub)
    (a : C(ProductDisk E g F h,D.space)) (va : ∀ p, v (a p) = p.val)
    (ha : Set.MapsTo a (faces E g F h) D.sub)
    (wa : ∀ p, base (E.sum F) j (w (a p)) = base E g p.val.1)
    (b : Set.MapsTo (w.comp a) (both A B c).sub (relative C).sub)
    (u : r D (spherePair C) w hw (RelativeKSpec.mk C.model.rep) =
      r D (prod (spherePair A) (spherePair B)) v hv
        (m _ _ (RelativeKSpec.mk A.model.rep) (RelativeKSpec.mk B.model.rep)))
    (q : ℤ) x :
    act e r m (relative A) (spherePair B) (both A B c)
      ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i)
      (RelativeKSpec.mk B.model.rep) q (thom A e r m q x) =
    Products.pull e r (both A B c) (relative C) q.natAbs (w.comp a) b (thom C e r m q x) := by
  unfold thom act Products.pull
  simp only [Equiv.apply_symm_apply]
  rw [leftNat L H,L.assoc,H.comp,H.comp,H.comp]
  apply congrArg (e _ _).symm
  let T := cube P q.natAbs
  let t : C((cube (both A B c) q.natAbs).space,(prod T D).space) :=
    ⟨fun y => ((y.1,base E g y.2.val.1),a y.2),
      (continuous_fst.prodMk ((base E g).continuous.comp
        (continuous_subtype_val.comp continuous_snd).fst)).prodMk (a.continuous.comp continuous_snd)⟩
  have ht : Set.MapsTo t (cube (both A B c) q.natAbs).sub (prod T D).sub := by
    rintro y (i|((i|i)|i))
    · exact Or.inl (Or.inl i)
    · exact Or.inr (ha (show y.2 ∈ faces E g F h from Or.inl i))
    · exact Or.inl (Or.inr i)
    · exact Or.inr (ha (show y.2 ∈ faces E g F h from Or.inr i))
  trans r _ _ t ht (m T D (e P _ x) (r D (spherePair C) w hw (RelativeKSpec.mk C.model.rep)))
  · rw [u,rightNat L H,H.comp]
    refine pullEq (r := r) ?_ _
    intro y
    exact congrArg (fun z => ((y.1,base E g y.2.val.1),z)) (va y.2).symm
  · rw [rightNat L H,H.comp]
    refine pullEq (r := r) ?_ _
    intro y
    exact congrArg (fun z => ((y.1,z),w (a y.2))) (wa y.2).symm

lemma independence (L : Laws m r) (H : Functorial r) (J : bundleType.{0}) :
    Independence e r m := by
  intro P E g h A B
  obtain ⟨d,hd,hs,s,z,hz,eq⟩ := (J E g).2.2.2.2.1 h A.model B.model
  have p (y : Disk E g) : base E h (d y) = base E g y := by
    change E.proj (d y).val = _
    rw [hd]
    rfl
  have b (y : Disk E g) : y ∈ (relative A).sub ↔ d y ∈ (relative B).sub := by
    change (_ ∨ base E g y ∈ P.sub) ↔ (_ ∨ base E h (d y) ∈ P.sub)
    rw [p,hs]
  refine ⟨d,hd,b,fun y i => (b y).mp i,?_⟩
  intro q x
  have u := (L.pull (spherePair A) (spherePair B) ⟨d,d.continuous⟩ s B.model.rep
    (RelativeKSpec.mk A.model.rep)).mpr ⟨z,hz,eq.symm⟩
  have a := commute (e := e) L H A B (ContinuousMap.id _) (fun _ i => i)
    ⟨d,d.continuous⟩ (fun y i => (b y).mp i) s (fun y => (p y).symm) u.symm q x
  have i : Products.pull e r P P q.natAbs (ContinuousMap.id _) (fun _ i => i) x = x := by
    unfold Products.pull
    exact (congrArg (e _ _).symm (H.id _ _)).trans (Equiv.symm_apply_apply _ _)
  rwa [i] at a

lemma iteration (L : Laws m r) (H : Functorial r) (J : KoszulClassSpec.productType.{0}) :
    Iteration e r m := by
  intro P E F g h j hj A B C
  obtain ⟨_,_,_,_,_,_,c,_,_,_,cl,d,hd,hs,s,u⟩ :=
    J m r L E F g h j hj A.model B.model C.model
  have p (y : ProductDisk E g F h) : base (E.sum F) j (d y) = base E g y.val.1 := by
    change (E.sum F).proj (d y).val = _
    rw [hd]
    rfl
  have b (y : ProductDisk E g F h) : y ∈ (both A B c).sub ↔ d y ∈ (relative C).sub := by
    change ((y.val.1 ∈ Thom.boundary E g ∨ base E g y.val.1 ∈ P.sub) ∨
      y.val.2 ∈ Thom.boundary F h) ↔
      (d y ∈ Thom.boundary (E.sum F) j ∨ base (E.sum F) j (d y) ∈ P.sub)
    rw [p,← hs]
    change (_ ∨ _) ↔ ((y.val.1 ∈ Thom.boundary E g ∨ y.val.2 ∈ Thom.boundary F h) ∨ _)
    tauto
  refine ⟨c,d,hd,b,fun y i => (b y).mp i,?_⟩
  let := A.haus
  let := B.haus
  let := c
  let D : Pair := ⟨_,_,cl⟩
  exact iterate L H A B C c D ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i)
    ⟨d,d.continuous⟩ s (ContinuousMap.id _) (fun _ => rfl) (fun _ i => i)
    p (fun y i => (b y).mp i) u

def Bij (e : Compare.{0}) (r : Pull.{0}) (m : Product.{0}) : Prop :=
  ∀ (P : Pair.{0}) (E : PlaneBundle ℂ P.space) (g : E.Metric) (A : Data P E g) (q : ℤ),
    Function.Bijective (thom A e r m q)

lemma iso (L : Laws m r) (H : Functorial r) (C : ∀ P n, Comparison P n (e P n))
    (a : Bij e r m) : Iso e r m := by
  intro P E g A q
  exact ⟨{ toEquiv := Equiv.ofBijective _ (a P E g A q)
           map_add' := additive L H C P (spherePair A) (relative A)
             ⟨fun p => (base E g p,p),(base E g).continuous.prodMk continuous_id⟩
             (fun _ i => Or.symm i) (RelativeKSpec.mk A.model.rep) q },fun _ => rfl⟩


lemma pullHomeo (H : Functorial r) (P Q : Pair.{0}) (d : P.space ≃ₜ Q.space)
    (s : ∀ y, y ∈ P.sub ↔ d y ∈ Q.sub) (q : ℤ) :
    Function.Bijective (Products.pull e r P Q q.natAbs ⟨d,d.continuous⟩
      (fun y i => (s y).mp i)) := by
  have b : Set.MapsTo d.symm Q.sub P.sub := by
    intro y i
    rw [s,Homeomorph.apply_symm_apply]
    exact i
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨Products.pull e r Q P q.natAbs ⟨d.symm,d.symm.continuous⟩ b,?_,?_⟩
  · intro x
    unfold Products.pull
    rw [Equiv.apply_symm_apply,H.comp]
    apply (Equiv.symm_apply_eq _).mpr
    refine (pullEq (r := r) ?_ _).trans (H.id _ _)
    intro y
    exact Prod.ext rfl (d.apply_symm_apply y.2)
  · intro x
    unfold Products.pull
    rw [Equiv.apply_symm_apply,H.comp]
    apply (Equiv.symm_apply_eq _).mpr
    refine (pullEq (r := r) ?_ _).trans (H.id _ _)
    intro y
    exact Prod.ext rfl (d.symm_apply_apply y.2)

variable {F : PlaneBundle ℂ P.space} {h : F.Metric}

def second (A : Data P E g) (B : Data P F h) (c : CompactSpace (ProductDisk E g F h))
    (e : Compare.{0}) (r : Pull.{0}) (m : Product.{0}) (q : ℤ) :=
  act e r m (relative A) (spherePair B) (both A B c)
    ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i) (RelativeKSpec.mk B.model.rep) q

/-- Positive ranks suffice here. In stabilization we add an extra trivial line
to the complement, even for the original bundle of rank zero. -/
def TrivialCase (e : Compare.{0}) (r : Pull.{0}) (m : Product.{0}) : Prop :=
  ∀ (P : Pair.{0}) (E : PlaneBundle ℂ P.space) (g : E.Metric) (A : Data P E g) (q : ℤ)
    (n : ℕ), E.Iso (.trivial ℂ P.space (n+1)) → Function.Bijective (thom A e r m q)

lemma stabilize (H : Functorial r) (J : bundleType.{0}) (I : Iteration e r m)
    (M : ∀ (P : Pair.{0}) (E : PlaneBundle ℂ P.space), Nonempty E.Metric)
    (K : BundleGroup.complementType.{0}) (T : TrivialCase e r m)
    (A : Data P E g) (q : ℤ) :
    ∃ (F : PlaneBundle ℂ P.space) (h : F.Metric) (B : Data P F h)
      (c : CompactSpace (ProductDisk E g F h)),
      Function.Bijective (second A B c e r m q ∘ thom A e r m q) := by
  obtain ⟨F₀,n,⟨a₀⟩⟩ := K E
  let W := PlaneBundle.trivial ℂ P.space 1
  let F := F₀.sum W
  let a := BundleGroup.isoTrans (BundleGroup.isoSymm (BundleGroup.assocIso E F₀ W))
    (BundleGroup.isoTrans (BundleGroup.sumIso a₀ (BundleGroup.isoRefl W)) (Gluing.trivialSum P.space n 1))
  obtain ⟨h⟩ := M P F
  obtain ⟨c,t,b,⟨z⟩,_⟩ := J F h
  let B : Data P F h := ⟨c,t,b,z⟩
  obtain ⟨j,hj⟩ := ((J E g).2.2.2.2.2 F h).2.1
  obtain ⟨d,u,s,⟨y⟩,_⟩ := J (E.sum F) j
  let C : Data P (E.sum F) j := ⟨d,u,s,y⟩
  obtain ⟨w,f,_,hf,l,eq⟩ := I hj A B C
  refine ⟨F,h,B,w,?_⟩
  have a₁ := pullHomeo (e := e) H (both A B w) (relative C) f hf q
  have hcomp : second A B w e r m q ∘ thom A e r m q =
      Products.pull e r (both A B w) (relative C) q.natAbs ⟨f,f.continuous⟩ l ∘ thom C e r m q := funext (eq q)
  rw [hcomp]
  exact a₁.comp (T P _ _ C q n a)

lemma second_inj (L : Laws m r) (H : Functorial r)
    (A : Data P E g) (B : Data P F h) (c : CompactSpace (ProductDisk E g F h))
    {V : PlaneBundle ℂ (relative A).space} {k : V.Metric} (C : Data (relative A) V k)
    (d : C(Disk V k,Disk F h)) (s : Set.MapsTo d (spherePair C).sub (spherePair B).sub)
    (p : ∀ y, base E g (base V k y) = base F h (d y))
    (u : RelativeKSpec.mk C.model.rep =
      r (spherePair C) (spherePair B) d s (RelativeKSpec.mk B.model.rep)) (q : ℤ)
    (i : Function.Injective (thom C e r m q)) :
    Function.Injective (second A B c e r m q) := by
  let f : C(Disk V k,ProductDisk E g F h) :=
    ⟨fun y => ⟨(base V k y,d y),p y⟩, ((base V k).continuous.prodMk d.continuous).subtype_mk _⟩
  have l : Set.MapsTo f (relative C).sub (both A B c).sub :=
    fun _ j => Or.imp id (fun t => s t) (Or.symm j)
  have a (x : KU (relative A) q) :
      thom C e r m q x = Products.pull e r (relative C) (both A B c) q.natAbs f l
        (second A B c e r m q x) := by
    unfold thom second act Products.pull
    rw [u,rightNat L H,H.comp,Equiv.apply_symm_apply,H.comp]
    rfl
  intro x y hxy
  apply i
  rw [a,a,hxy]

def PullClass (r : Pull.{0}) : Prop :=
  ∀ {P Q : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    {G : PlaneBundle ℂ Q.space} {k : G.Metric} (A : Data P E g) (B : Data Q G k)
    (f : C(P.space,Q.space)) (a : E.MapOver G f), (∀ x, Function.Bijective (a.linear x)) →
    (∀ x v w, G.inner k (f x) (a.linear x v) (a.linear x w) = E.inner g x v w) →
    ∃ d : C(Disk E g,Disk G k),
      (∀ p, (d p).val = G.point (f (base E g p)) (a.linear _ (E.vector p.val))) ∧
      ∃ s : Set.MapsTo d (spherePair A).sub (spherePair B).sub,
        RelativeKSpec.mk A.model.rep =
          r (spherePair A) (spherePair B) d s (RelativeKSpec.mk B.model.rep)

lemma natural (L : Laws m r) (H : Functorial r) (U : PullClass r) : Natural e r m := by
  intro P Q E g G k A B f l a ha hi
  obtain ⟨d,hd,s,u⟩ := U A B f a ha hi
  have p (y : Disk E g) : f (base E g y) = base G k (d y) := by
    change _ = G.proj (d y).val
    rw [hd]
    rfl
  have b : Set.MapsTo d (relative A).sub (relative B).sub := by
    rintro y (i|i)
    · exact Or.inl (s i)
    · exact Or.inr (show base G k (d y) ∈ Q.sub by rw [← p]; exact l i)
  exact ⟨d,hd,b,commute L H A B f l d b s p u⟩

def projection (f : C(P.space,Q.space)) (G : PlaneBundle ℂ Q.space) :
    (G.pullback f).MapOver G f where
  linear _ := LinearMap.id
  continuous := by
    convert (pullbackTotal G f).continuous using 1
    funext ⟨n,⟨⟨x,hx⟩,v⟩⟩
    subst n
    rfl

/-- A complement gives injectivity for every compact pair. Apply injectivity again
to the pullback of the complement over the first disk bundle to cancel the second map. -/
lemma bij_of_trivial (L : Laws m r) (H : Functorial r) (U : PullClass r)
    (J : bundleType.{0}) (I : Iteration e r m)
    (M : ∀ (P : Pair.{0}) (E : PlaneBundle ℂ P.space), Nonempty E.Metric)
    (K : BundleGroup.complementType.{0}) (T : TrivialCase e r m) : Bij e r m := by
  intro P E g A q
  obtain ⟨F,h,B,c,b⟩ := stabilize H J I M K T A q
  refine ⟨b.1.of_comp,?_⟩
  let f : C((relative A).space,P.space) := base E g
  let V := F.pullback f
  let k := pullbackMetric F h f
  let := A.compact
  let := A.haus
  obtain ⟨c',t',s',⟨z⟩,_⟩ := J V k
  let C : Data (relative A) V k := ⟨c',t',s',z⟩
  obtain ⟨_,_,_,_,b'⟩ := stabilize H J I M K T C q
  obtain ⟨d,hd,s,u⟩ := U C B f (projection f F) (fun _ => Function.bijective_id)
    (fun _ _ _ => rfl)
  have p (y : Disk V k) : base E g (base V k y) = base F h (d y) := by
    change _ = F.proj (d y).val
    rw [hd]
    rfl
  have i := second_inj (e := e) L H A B c C d s p u q b'.1.of_comp
  intro y
  obtain ⟨x,hx⟩ := b.2 (second A B c e r m q y)
  exact ⟨x,i hx⟩

lemma functorial : Functorial ProductOperator.pullback := by
  refine ⟨ProductOperator.pullback_add,?_,ProductOperator.pull_comp⟩
  intro P x
  apply (ProductOperator.idx P).injective
  rw [← res_idx,res_id]

lemma metrics (P : Pair.{0}) (E : PlaneBundle ℂ P.space) : Nonempty E.Metric := by
  have (n : ℕ) : CompactSpace (Level E.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq E.rank.continuous continuous_const).isCompact
  exact ⟨fun n => Classical.choice (Complement.metric (E.part n))⟩

def data (P : Pair.{0}) (E : PlaneBundle ℂ P.space) (g : E.Metric) : Data P E g :=
  ⟨Koszul.disk_compact E g,Koszul.disk_haus E g,Koszul.boundary_closed E g,
    Classical.choice (Koszul.model_exists g)⟩

open ProductOperator BundleGroup in
def transfer (a : E.Iso F) (h : F.Metric) : E.Metric :=
  formMetric E (fun x v w => F.inner h x (a.hom.linear x w) (a.hom.linear x v))
    (fun x v w => (h _).symm ⟨x,rfl⟩ _ _)
    (by intro x v w z; rw [map_add]; exact (h _).add ⟨x,rfl⟩ _ _ _)
    (by intro x v r w; rw [map_smul]; exact (h _).smul ⟨x,rfl⟩ _ r _)
    (by
      intro x v hv
      apply (h _).pos ⟨x,rfl⟩
      exact (map_ne_zero_iff _ (Function.LeftInverse.injective (a.left x))).mpr hv)
    (by
      intro T _ x hx v w hv hw
      exact metric_cont h x hx _ _ ((isoGood a x w).mp hw) ((isoGood a x v).mp hv))

lemma disk_ext {x y : Disk E g} {a b : Disk F h}
    (i : E.Iso F) (ha : a.val = F.point (base E g x) (i.hom.linear _ (E.vector x.val)))
    (hb : b.val = F.point (base E g y) (i.hom.linear _ (E.vector y.val)))
    (eq : a = b) : x = y := by
  let back (v : F.Total) := E.point (F.proj v) (i.inv.linear _ (F.vector v))
  have e (p : Disk E g) :
      back (F.point (base E g p) (i.hom.linear _ (E.vector p.val))) = p.val := by
    change E.point (E.proj p.val) (i.inv.linear _ (i.hom.linear _ (E.vector p.val))) = _
    rw [i.left,Transport.point_vector]
  apply Subtype.ext
  exact (e x).symm.trans ((congrArg back (ha.symm.trans ((congrArg Subtype.val eq).trans hb))).trans (e y))

lemma disk_onto (i : E.Iso F) (d : C(Disk E (transfer i h), Disk F h))
    (hd : ∀ x, (d x).val = F.point (base _ _ x) (i.hom.linear _ (E.vector x.val))) :
    Function.Surjective d := by
  rintro ⟨⟨n,⟨⟨x,hx⟩,w⟩⟩,hw⟩
  subst n
  have a : normSq E (transfer i h) (E.point x (i.inv.linear x w)) ≤ 1 := by
    change RCLike.re (F.inner h x (i.hom.linear x (i.inv.linear x w))
      (i.hom.linear x (i.inv.linear x w))) ≤ 1
    rw [i.right]
    exact hw
  refine ⟨⟨_,a⟩,Subtype.ext ((hd _).trans ?_)⟩
  exact congrArg (F.point x) (i.right x w)

lemma transport_bij (H : Functorial r) (N : Natural e r m) (I : Independence e r m)
    (A : Data P E g) (B : Data P F h) (i : E.Iso F) (q : ℤ)
    (b : Function.Bijective (thom B e r m q)) : Function.Bijective (thom A e r m q) := by
  let C := data P E (transfer i h)
  obtain ⟨d,hd,l,u⟩ := N C B (ContinuousMap.id _) (fun _ t => t) i.hom
    (fun x => ⟨Function.LeftInverse.injective (i.left x),Function.RightInverse.surjective (i.right x)⟩)
    (fun _ _ _ => rfl)
  let := C.compact
  let := B.haus
  let a := (Equiv.ofBijective d ⟨fun x y => disk_ext i (hd x) (hd y),disk_onto i d hd⟩).toHomeomorphOfContinuousClosed
    d.continuous d.continuous.isClosedMap
  have ha (y) : y ∈ (relative C).sub ↔ a y ∈ (relative B).sub := by
    change _ ↔ (normSq F h (d y).val = 1 ∨ F.proj (d y).val ∈ P.sub)
    rw [hd]
    rcases y with ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,_⟩
    subst n
    rfl
  have t : thom C e r m q = Products.pull e r (relative C) (relative B) q.natAbs d l ∘
      thom B e r m q := by
    funext x
    have idp : Products.pull e r P P q.natAbs (ContinuousMap.id _) (fun _ v => v) x = x := by
      unfold Products.pull
      exact (congrArg (e _ _).symm (H.id _ _)).trans (Equiv.symm_apply_apply _ _)
    exact (congrArg (thom C e r m q) idp.symm).trans (u q x)
  obtain ⟨w,_,hw,j,v⟩ := I A C
  have t' : thom A e r m q = Products.pull e r (relative A) (relative C) q.natAbs
      ⟨w,w.continuous⟩ j ∘ thom C e r m q := funext (v q)
  rw [t',t]
  exact (pullHomeo (e := e) H (relative A) (relative C) w hw q).comp ((pullHomeo (e := e) H (relative C) (relative B) a ha q).comp b)

lemma point_injective (E : PlaneBundle ℂ P.space) (x : P.space) : Function.Injective (E.point x) := by
  intro v w e
  have a := eq_of_heq (Sigma.mk.inj e).2
  exact eq_of_heq (Bundle.TotalSpace.mk.inj a).2

/-- The disk of the pulled back bundle maps homeomorphically to the fiber
product by recording its base point and its vector in the second disk. -/
lemma second_bij (L : Laws m r) (H : Functorial r) (U : PullClass r)
    (A : Data P E g) (B : Data P F h) (c : CompactSpace (ProductDisk E g F h)) (q : ℤ)
    (b : Function.Bijective (thom (data (relative A) (F.pullback (base E g))
      (pullbackMetric F h (base E g))) e r m q)) :
    Function.Bijective (second A B c e r m q) := by
  let f : C((relative A).space,P.space) := base E g
  let V := F.pullback f
  let k := pullbackMetric F h f
  let C := data (relative A) V k
  obtain ⟨d,hd,s,u⟩ := U C B f (projection f F) (fun _ => Function.bijective_id)
    (fun _ _ _ => rfl)
  have p (y : Disk V k) : base E g (base V k y) = base F h (d y) := by
    change _ = F.proj (d y).val
    rw [hd]
    rfl
  let w : C(Disk V k,ProductDisk E g F h) :=
    ⟨fun y => ⟨(base V k y,d y),p y⟩, ((base V k).continuous.prodMk d.continuous).subtype_mk _⟩
  have wi : Function.Injective w := by
    rintro ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,hv⟩ ⟨⟨m,⟨⟨y,hy⟩,z⟩⟩,hz⟩ a
    subst n m
    have b : x = y := congrArg (fun t => t.val.1) a
    subst y
    have l := congrArg (fun t => t.val.2.val) a
    change (d _).val = (d _).val at l
    rw [hd,hd] at l
    have eq : v = z := point_injective (P := P) F (f x) l
    subst z
    rfl
  have ws : Function.Surjective w := by
    rintro ⟨⟨x,⟨⟨n,⟨⟨y,hy⟩,z⟩⟩,hz⟩⟩,a⟩
    subst n
    change f x = y at a
    subst y
    let t : Disk V k := ⟨V.point x z,hz⟩
    exact ⟨t,Subtype.ext (Prod.ext rfl (Subtype.ext (hd t)))⟩
  let := C.compact
  let := A.haus
  let := B.haus
  let a := (Equiv.ofBijective w ⟨wi,ws⟩).toHomeomorphOfContinuousClosed
    w.continuous w.continuous.isClosedMap
  have ha (y : Disk V k) : y ∈ (relative C).sub ↔ a y ∈ (both A B c).sub := by
    change (_ ∨ _) ↔ (base V k y ∈ (relative A).sub ∨ normSq F h (d y).val = 1)
    rw [hd,or_comm]
    rcases y with ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,_⟩
    subst n
    rfl
  have l : Set.MapsTo w (relative C).sub (both A B c).sub := fun y i => (ha y).mp i
  have eq (x : KU (relative A) q) :
      thom C e r m q x = Products.pull e r (relative C) (both A B c) q.natAbs w l
        (second A B c e r m q x) := by
    unfold thom second act Products.pull
    rw [u,rightNat L H,H.comp,Equiv.apply_symm_apply,H.comp]
    rfl
  refine ⟨second_inj L H A B c C d s p u q b.1,?_⟩
  intro y
  obtain ⟨x,hx⟩ := b.2 (Products.pull e r (relative C) (both A B c) q.natAbs w l y)
  exact ⟨x,(pullHomeo (e := e) H (relative C) (both A B c) a ha q).1 ((eq x).symm.trans hx)⟩

abbrev triv (P : Pair.{0}) (n : ℕ) := PlaneBundle.trivial ℂ P.space n

def LineCase (e : Compare.{0}) (r : Pull.{0}) (m : Product.{0}) : Prop :=
  ∀ (P : Pair.{0}), ∃ g : (triv P 1).Metric, ∀ q, Function.Bijective (thom (data P _ g) e r m q)

lemma trivial_of_line (L : Laws m r) (H : Functorial r) (U : PullClass r)
    (I : Iteration e r m) (D : Independence e r m) (T : LineCase e r m) :
    TrivialCase e r m := by
  intro P E g A q n
  have N : Natural e r m := natural L H U
  induction n generalizing E with
  | zero =>
    intro a
    obtain ⟨k,b⟩ := T P
    exact transport_bij H N D A (data P _ k) a q (b q)
  | succ n ih =>
    intro a
    obtain ⟨k⟩ := metrics P (triv P (n+1))
    let X := data P _ k
    obtain ⟨l,y⟩ := T P
    let Y := data P _ l
    obtain ⟨j,hj⟩ := ((Koszul.bundle (triv P (n+1)) k).2.2.2.2.2 (triv P 1) l).2.1
    let Z := data P _ j
    apply transport_bij H N D A Z (BundleGroup.isoTrans a
      (BundleGroup.isoSymm (Gluing.trivialSum P.space (n+1) 1))) q
    obtain ⟨c,d,_,hd,b,eq⟩ := I hj X Y Z
    obtain ⟨s,t⟩ := T (relative X)
    have sy : Function.Bijective (second X Y c e r m q) := by
      apply second_bij L H U
      exact transport_bij H N D _ (data (relative X) _ s)
        (Gluing.pullTrivial (base _ _) 1) q (t q)
    have sx := ih _ _ X (BundleGroup.isoRefl _)
    have hh := pullHomeo (e := e) H (both X Y c) (relative Z) d hd q
    have hc : Function.Bijective (Products.pull e r (both X Y c) (relative Z) q.natAbs
        ⟨d,d.continuous⟩ b ∘ thom Z e r m q) := by
      have a : second X Y c e r m q ∘ thom X e r m q =
          Products.pull e r (both X Y c) (relative Z) q.natAbs ⟨d,d.continuous⟩ b ∘
            thom Z e r m q := funext (eq q)
      rw [← a]
      exact sy.comp sx
    refine ⟨hc.1.of_comp,fun y => ?_⟩
    obtain ⟨x,hx⟩ := hc.2 (Products.pull e r (both X Y c) (relative Z) q.natAbs ⟨d,d.continuous⟩ b y)
    exact ⟨x,hh.1 hx⟩

namespace Line
open OnePoint BottSpec FamilyLoops
open scoped ComplexConjugate

def radial (z : ℂ) : S2 :=
  if ‖z‖ = 1 then ∞ else ↑(z / (1 - (‖z‖ : ℂ)))

lemma denom {z : ℂ} (a : ‖z‖ ≠ 1) : (1 - (‖z‖ : ℂ)) ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast Ne.symm a)

lemma radial_coe {z : ℂ} (hz : ‖z‖ < 1) :
    radial z = ↑(z / (1 - (‖z‖ : ℂ))) := ite_eq_right hz.ne

lemma radial_norm {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z / (1 - (‖z‖ : ℂ))‖ = ‖z‖ / (1 - ‖z‖) := by
  rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hz)]

lemma radial_cont : Continuous radial := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : ‖z‖ = 1
  · have nz : z ≠ 0 := by intro e; simp [e] at h
    have c : ContinuousAt (fun y : ℂ => reciprocal ((1 - (‖y‖ : ℂ)) / y)) z :=
      reciprocalContinuous.continuousAt.comp
        ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_norm)).continuousAt.div
          continuousAt_id nz)
    apply c.congr
    filter_upwards [isOpen_ne.mem_nhds nz] with y hy
    by_cases e : ‖y‖ = 1
    · simp [radial,reciprocal,e]
    · simp [radial,reciprocal,e,div_ne_zero (denom e) hy]
  · have c : ContinuousAt (fun y : ℂ => (↑(y / (1 - (‖y‖ : ℂ))) : S2)) z :=
      OnePoint.continuous_coe.continuousAt.comp
        (continuousAt_id.div (continuous_const.sub
          (Complex.continuous_ofReal.comp continuous_norm)).continuousAt (denom h))
    apply c.congr
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h)]
      with y hy
    exact (ite_eq_right (show ‖y‖ ≠ 1 from hy)).symm

def shrink (z : ℂ) := z / (1 + (‖z‖ : ℂ))

lemma shrink_norm (z : ℂ) : ‖shrink z‖ = ‖z‖ / (1 + ‖z‖) := by
  rw [shrink,norm_div,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma small (z : ℂ) : ‖shrink z‖ < 1 := by
  rw [shrink_norm,div_lt_one (by positivity)]
  linarith

lemma radial_shrink (z : ℂ) : radial (shrink z) = ↑z := by
  rw [radial_coe (small z),shrink_norm,shrink]
  congr 1
  push_cast
  have a : (1 + (‖z‖ : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + ‖z‖ ≠ 0 by positivity)
  rw [one_sub_div a]
  simp [a]

lemma radial_inj {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : radial z = radial w) : z = w := by
  rw [radial_coe hz,radial_coe hw,OnePoint.coe_eq_coe] at h
  have a := congrArg norm h
  rw [radial_norm hz,radial_norm hw,div_eq_div_iff (by linarith) (by linarith)] at a
  have b : ‖z‖ = ‖w‖ := by linarith
  rw [b] at h
  exact (div_left_inj' (denom hw.ne)).mp h


open RelativeKSpec BundleGroup
abbrev V := Fin 1 → ℂ
def co (v : V) := v 0
lemma kill (a : ℂ) (h : a = -a) : a = 0 := by linear_combination h / 2

def standard (P : Pair.{0}) : (triv P 1).Metric :=
  ProductOperator.formMetric (triv P 1) (fun _ (x y : V) => star (x 0) * y 0)
    (by intro x v w; simp [star_mul,mul_comm])
    (by intro x v w z; exact mul_add _ _ _)
    (by intro x v r w; exact mul_left_comm _ _ _)
    (by
      intro x v hv
      change V at v
      have h : (v : V) 0 ≠ 0 := fun a => hv (funext fun i => by rw [Subsingleton.elim i 0]; exact a)
      exact (show 0 < (star ((v : V) 0) * v 0 : ℂ).re by
        rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
        exact sq_pos_of_pos (norm_pos_iff.mpr h)))
    (by
      intro T _ x hx v w hv hw
      exact (((continuous_apply (A := fun _ : Fin 1 => ℂ) 0).comp ((trivialGood _ x hx v).mp hv)).star).mul
        ((continuous_apply (A := fun _ : Fin 1 => ℂ) 0).comp ((trivialGood _ x hx w).mp hw)))

variable (P : Pair.{0})
abbrev Dsk := Disk (triv P 1) (standard P)
abbrev π₁ := base (triv P 1) (standard P)
def val (y : Dsk P) : ℂ := co ((triv P 1).vector y.val)
lemma val_cont : Continuous (val P) := by
  refine (continuous_apply (A := fun _ : Fin 1 => ℂ) 0).comp (f := fun p : Dsk P => (triv P 1).vector p.val) ?_
  apply (trivialGood 1 (π₁ P) (π₁ P).continuous _).mp
  exact continuous_subtype_val.congr fun p => (Transport.point_vector _ p.val).symm

lemma norm_eq (p : (triv P 1).Total) : normSq (triv P 1) (standard P) p =
    ‖co ((triv P 1).vector p)‖ ^ 2 := by
  rcases p with ⟨n,⟨⟨x,hx⟩,v⟩⟩
  subst n
  change V at v
  change (star ((v : V) 0) * v 0 : ℂ).re = ‖(v : V) 0‖ ^ 2
  rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

lemma norm_le (y : Dsk P) : ‖val P y‖ ≤ 1 := by
  have a : ‖val P y‖ ^ 2 ≤ 1 := (norm_eq P y.val) ▸ y.property
  nlinarith

abbrev A := data P _ (standard P)
lemma face_iff (y : Dsk P) : y ∈ (spherePair (A P)).sub ↔ ‖val P y‖ = 1 := by
  change normSq _ _ _ = 1 ↔ _
  rw [norm_eq]
  change ‖val P y‖ ^ 2 = 1 ↔ _
  constructor
  · intro a; nlinarith [norm_nonneg (val P y)]
  · intro a; rw [a,one_pow]

def qmap : C(Dsk P,S2) := ⟨fun p => radial (val P p),radial_cont.comp (val_cont P)⟩

abbrev L := (A P).model.L

def ev (x : P.space) : (L P).plus.Fiber x →ₗ[ℂ] V where
  toFun a _ := (L P).form x (a,0) 0 Fin.elim0
  map_add' := by
    intro a b
    rw [show (a+b,(0 : (L P).minus.Fiber x)) = (a,0)+(b,0) by simp,map_add]; rfl
  map_smul' := by
    intro c a
    rw [show (c • a,(0 : (L P).minus.Fiber x)) = c • (a,0) by simp,_root_.map_smul]; rfl

def od (x : P.space) : (L P).minus.Fiber x →ₗ[ℂ] V where
  toFun b _ := (L P).form x (0,b) 1 (fun _ => (1 : V))
  map_add' := by
    intro a b
    rw [show ((0 : (L P).plus.Fiber x),a+b) = (0,a)+(0,b) by simp,map_add]; rfl
  map_smul' := by
    intro c a
    rw [show ((0 : (L P).plus.Fiber x),c • a) = c • (0,a) by simp,_root_.map_smul]; rfl

/-- Degree zero evaluated on the empty tuple and degree one evaluated on
the unit vector give the even and odd coordinates on the exterior algebra. -/
lemma eval_bij (x : P.space) : Function.Bijective (ev P x) ∧ Function.Bijective (od P x) := by
  have inj (a : (L P).plus.Fiber x) (b : (L P).minus.Fiber x)
      (h : (L P).form x (a,b) 0 Fin.elim0 = 0)
      (k : (L P).form x (a,b) 1 (fun _ => (1 : V)) = 0) : (a,b) = 0 := by
    apply (L P |>.form x).injective
    rw [map_zero]
    funext n
    match n with
    | 0 =>
      apply AlternatingMap.ext; intro v; rw [Subsingleton.elim v Fin.elim0]; exact h
    | 1 =>
      apply AlternatingMap.ext; intro v
      change Fin 1 → V at v
      have e : v = fun _ => ((v 0 : V) 0) • (1 : V) := by
        funext i j
        rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
        exact (mul_one _).symm
      change (L P).form x (a,b) 1 v = 0
      rw [e,AlternatingMap.map_smul_univ,k,smul_zero]
    | n+2 => exact Koszul.high_zero _ (by change 1 < n+2; omega)
  have ie : Function.Injective (ev P x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have t := (L P).parity x a 0 1
    rw [neg_zero,pow_one,neg_smul,one_smul] at t
    exact congrArg Prod.fst (inj a 0 (congrFun ha 0)
      (by apply kill; exact congrArg (fun f => f (fun _ => (1 : V))) t))
  have io : Function.Injective (od P x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    have t := (L P).parity x 0 b 0
    rw [show ((0 : (L P).plus.Fiber x),-b) = -(0,b) by simp,map_neg,Pi.neg_apply,
      pow_zero,one_smul] at t
    exact congrArg Prod.snd (inj 0 b (by apply kill; exact congrArg (fun f => f Fin.elim0) t.symm) (congrFun hb 0))
  have d := Koszul.parity_dim (L P) x
  have f : Module.finrank ℂ ((triv P 1).Fiber x) = 1 := by change Module.finrank ℂ V = 1; simp [V]
  rw [f] at d
  have a := LinearMap.finrank_le_finrank_of_injective ie
  have b := LinearMap.finrank_le_finrank_of_injective io
  have c : Module.finrank ℂ V = 1 := by simp [V]
  exact ⟨⟨ie,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp ie⟩,
    ⟨io,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp io⟩⟩

open DualLine
/-- The change of frame from the inner chart to the outer chart. On the
circle of the original disk this is exactly the Koszul boundary operator. -/
def phase (w : ℂ) : ℂ := star (w / (‖w‖ : ℂ))

lemma nonzero {w : ℂ} (h : radial w ∈ disk true) : w ≠ 0 := by
  rintro rfl
  have : radial 0 = ((0 : ℂ) : S2) := by simp [radial]
  rw [this] at h
  have a : 1 ≤ ‖(0 : ℂ)‖ := h.resolve_left (coe_ne_infty _)
  simp at a
  linarith

lemma phase_ne {w : ℂ} (h : radial w ∈ disk true) : phase w ≠ 0 := by
  have e := nonzero h
  simp [phase,e]

lemma overlap_phase (y : Dsk P) (w : Circle) (hw : (↑(z w) : S2) = qmap P y) :
    phase (val P y) = star (z w) := by
  have a : ‖val P y‖ < 1 := (norm_le P y).lt_of_ne (by
    intro t
    exact coe_ne_infty (z w) (hw.trans (ite_eq_left t)))
  change (↑(z w) : S2) = radial _ at hw
  rw [radial_coe a,OnePoint.coe_eq_coe] at hw
  have n := congrArg norm hw
  rw [radial_norm a,show ‖z w‖ = 1 from w.norm_coe,eq_div_iff (by linarith),one_mul] at n
  unfold phase
  rw [hw,← Complex.ofReal_one,← Complex.ofReal_sub,n]

open scoped Classical
def frame (y : Dsk P) : V ≃ₗ[ℂ] H.dual.Fiber (qmap P y) :=
  if h : qmap P y ∈ disk false then frameAt false ⟨_,h⟩
  else (LinearEquiv.smulOfNeZero ℂ V (phase (val P y))
    (phase_ne ((diskCover _).resolve_left h))).trans (frameAt true ⟨_,(diskCover _).resolve_left h⟩)

lemma change_frame (p : S2) (a : p ∈ disk false) (b : p ∈ disk true)
    (w : Circle) (hw : (↑(z w) : S2) = p) (v : V) :
    frameAt false ⟨p,a⟩ v = frameAt true ⟨p,b⟩ (star (z w) • v) := by
  subst p
  change frameAt false (BottSpec.boundary false w) v =
    frameAt true (BottSpec.boundary true w) _
  rw [frameRelation,smul_smul]
  have t : z w * star (z w) = 1 := by
    change (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,mul_inv_cancel₀ w.coe_ne_zero]
  rw [t,one_smul]

lemma outer (y : Dsk P) (h : qmap P y ∈ disk true) (v : V) :
    frame P y v = frameAt true ⟨_,h⟩ (phase (val P y) • v) := by
  unfold frame
  split
  · rename_i a
    obtain ⟨w,hw⟩ := onSeam _ a h
    rw [overlap_phase P y w hw]
    exact change_frame _ a h w hw v
  · rfl

lemma frame_cont {T : Type} [TopologicalSpace T] (y : C(T,Dsk P)) (v : T → V)
    (hv : Continuous v) :
    Good H.dual ((qmap P).comp y) (fun t => frame P (y t) (v t)) := by
  let q := (qmap P).comp y
  apply (byDisks q q.continuous _).mpr
  intro i
  let p : {t // q t ∈ disk i} → disk i := fun t => ⟨q t.val,t.property⟩
  have hp : Continuous p := (q.continuous.comp continuous_subtype_val).subtype_mk _
  cases i
  · apply ((frameGood false p hp _).mp (hv.comp continuous_subtype_val)).congr
    intro t
    dsimp only [Function.comp_apply]
    rw [frame,dite_eq_left (show qmap P (y t.val) ∈ disk false from t.property)]
    rfl
  · have c : Continuous (fun t : {t // q t ∈ disk true} => val P (y t.val)) :=
      (val_cont P).comp (y.continuous.comp continuous_subtype_val)
    have d := (c.div (Complex.continuous_ofReal.comp c.norm)
      (fun t => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
        (nonzero (show radial (val P (y t.val)) ∈ disk true from t.property))))).star
    apply ((frameGood true p hp _).mp (d.smul (hv.comp continuous_subtype_val))).congr
    intro t
    dsimp only [Function.comp_apply]
    rw [outer P _ (show qmap P (y t.val) ∈ disk true from t.property)]
    rfl


def S : Pair.{0} := ⟨S2,{∞},isClosed_singleton⟩
abbrev trivialS := PlaneBundle.trivial ℂ S2 1
def infPt (x : S.sub) : disk true := ⟨x.val,Or.inl x.property⟩

def seam : Identification (single H.dual) (single trivialS) (inc S.sub) (inc S.sub) := by
  let e := fun x : S.sub => (frameAt true (infPt x)).symm
  have a : Along (single H.dual) (single trivialS) (inc S.sub) (inc S.sub) (fun x => e x) := by
    intro T _ b v hv
    let p := fun t => infPt (b t)
    have hp : Continuous p := (continuous_subtype_val.comp b.continuous).subtype_mk _
    apply (trivialGood 1 _ ((inc S.sub).comp b).continuous _).mpr
    apply (frameGood true p hp _).mpr
    exact (show Good H.dual ((inc S.sub).comp b) v from hv).congr
      (fun t => congrArg (H.dual.point _) ((frameAt true (p t)).apply_symm_apply (v t)).symm)
  exact ⟨e,a,ProductOperator.inverse_along (E := H.dual) (F := trivialS) (A := S.sub) e a⟩

def hopfTriple : Triple S.sub := ofBundles H.dual trivialS seam

lemma on_face : Set.MapsTo (qmap P) (spherePair (A P)).sub S.sub := by
  intro y hy
  exact ite_eq_left ((face_iff P y).mp hy)

def link {E : PlaneBundle ℂ (Dsk P)} (F : PlaneBundle ℂ S2)
    (a : ∀ y : Dsk P, E.Fiber y ≃ₗ[ℂ] F.Fiber (qmap P y))
    (c : Along (single E) (single F) (ContinuousMap.id _) (qmap P) (fun y => a y)) :
    Identification (single E) (single F) (ContinuousMap.id _) (qmap P) := by
  let := (A P).compact
  let := (A P).haus
  let b := ProductOperator.identify (.atom E) (.atom (F.pullback (qmap P))) a (by
    intro T _ t v hv
    exact (pulled F _ t t.continuous _).mpr (c t v hv))
  exact Gluing.Classification.chain b (ProductOperator.pullLink F (qmap P))

def leftLink : Identification (single ((L P).plus.pullback (π₁ P))) (single H.dual)
    (ContinuousMap.id _) (qmap P) :=
  link P H.dual (fun y => (LinearEquiv.ofBijective (ev P (π₁ P y)) (eval_bij P _).1).trans
    (frame P y)) (by
      intro T _ t v hv
      apply frame_cont P t
      have u := Koszul.pos_good (L P) ((π₁ P).comp t) v
        ((pulled _ _ t t.continuous v).mp hv) 0 (fun _ => Fin.elim0) (fun i => Fin.elim0 i)
      exact continuous_pi (A := fun _ : Fin 1 => ℂ) fun _ => u)

def rightLink : Identification (single ((L P).minus.pullback (π₁ P))) (single trivialS)
    (ContinuousMap.id _) (qmap P) :=
  link P trivialS (fun y => LinearEquiv.ofBijective (od P (π₁ P y)) (eval_bij P _).2) (by
    intro T _ t v hv
    apply (trivialGood 1 _ ((qmap P).comp t).continuous _).mpr
    let x := (π₁ P).comp t
    have u := Koszul.neg_good (L P) x v ((pulled _ _ t t.continuous v).mp hv) 1
      (fun _ _ => (1 : V)) (fun i => (trivialGood 1 x x.continuous _).mpr continuous_const)
    exact continuous_pi (A := fun _ : Fin 1 => ℂ) fun _ => u)

lemma one_symbol (v : V) (l : Module.Dual ℂ V) (b : Forms V) :
    symbol v l b 1 (fun _ => 1) = l 1 * b 0 Fin.elim0 := by
  have t : b 2 = 0 := Koszul.high_zero _ (by decide)
  simp [symbol,contract,t,wedge,AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.smulRight_apply,Subsingleton.elim (Fin.removeNth 0 (fun _ : Fin 1 => (1 : V))) Fin.elim0]

lemma symbol_line (y : Dsk P) (a : (L P).plus.Fiber (π₁ P y)) :
    od P (π₁ P y) ((A P).model.D.up.linear y a) =
      star (val P y) • ev P (π₁ P y) a := by
  funext i
  change (L P).form (π₁ P y) (0,(A P).model.D.up.linear y a) 1 (fun _ => (1 : V)) = _
  have e := Koszul.up_formula (A P).model y a
  let b := (L P).form (π₁ P y) (a,0)
  change (L P).form (π₁ P y) (0,_) = symbol _ _ b at e
  rw [e]
  refine (one_symbol _ _ b).trans ?_
  change star (val P y) * 1 * b 0 Fin.elim0 = star (val P y) * b 0 Fin.elim0
  rw [mul_one]

lemma restriction : IsRestriction (A P).model.rep hopfTriple (qmap P) (on_face P) := by
  refine ⟨leftLink P,rightLink P,?_⟩
  intro y a
  let w : S.sub := ⟨qmap P y.val,on_face P y.property⟩
  change od P (π₁ P y.val) ((A P).model.D.up.linear y.val a) =
    (frameAt true (infPt w)).symm (frame P y.val (ev P (π₁ P y.val) a))
  rw [symbol_line P y.val a,outer P y.val (infPt w).property,
    phase,(face_iff P y.val).mp y.property,Complex.ofReal_one,div_one]
  exact ((frameAt true (infPt w)).symm_apply_apply _).symm


def graph (n : ℕ) : C((cube (relative (A P)) n).space,(prod (cube P n) S).space) :=
  ⟨fun y => ((y.1,π₁ P y.2),qmap P y.2),
    (continuous_fst.prodMk ((π₁ P).continuous.comp continuous_snd)).prodMk
      ((qmap P).continuous.comp continuous_snd)⟩

lemma graph_sub (n : ℕ) : Set.MapsTo (graph P n) (cube (relative (A P)) n).sub
    (prod (cube P n) S).sub := by
  rintro y (i|i|i)
  · exact Or.inl (Or.inl i)
  · exact Or.inr (on_face P i)
  · exact Or.inl (Or.inr i)

lemma interior {y : Dsk P} (a : y ∉ (spherePair (A P)).sub) : ‖val P y‖ < 1 :=
  (norm_le P y).lt_of_ne (fun t => a ((face_iff P y).mpr t))

lemma unique {x y : Dsk P} (a : π₁ P x = π₁ P y) (b : val P x = val P y) : x = y := by
  rcases x with ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,hv⟩
  rcases y with ⟨⟨m,⟨⟨y,hy⟩,w⟩⟩,hw⟩
  subst n m
  change x = y at a
  subst y
  change V at v w
  have eq : v = w := by funext i; rw [Subsingleton.elim i 0]; exact b
  subst w
  rfl

/-- Away from the collapsed sets, the inverse keeps the cube and base
coordinates and shrinks the affine sphere coordinate into the open disk. -/
lemma graph_bij (n : ℕ) : Set.BijOn (graph P n) (cube (relative (A P)) n).subᶜ
    (prod (cube P n) S).subᶜ := by
  have ht (y : (cube (relative (A P)) n).space) (a : y ∈ (cube (relative (A P)) n).subᶜ) :
      ‖val P y.2‖ < 1 := interior P (fun i => a (Or.inr (Or.inl i)))
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rintro ((i|i)|i)
    · exact hy (Or.inl i)
    · exact hy (Or.inr (Or.inr i))
    · change radial (val P y.2) = ∞ at i
      rw [radial_coe (ht y hy)] at i
      exact coe_ne_infty _ i
  · intro x hx y hy a
    exact Prod.ext (congrArg (fun p => p.1.1) a)
      (unique P (congrArg (fun p => p.1.2) a)
        (radial_inj (ht x hx) (ht y hy) (congrArg Prod.snd a)))
  · rintro ⟨⟨v,x⟩,z⟩ h
    change S2 at z
    cases z using OnePoint.rec with
    | infty => exact (h (Or.inr rfl)).elim
    | coe z =>
      let u := (triv P 1).point x (fun _ => shrink z)
      have a : normSq _ (standard P) u ≤ 1 := by
        rw [norm_eq]
        change ‖shrink z‖ ^ 2 ≤ 1
        nlinarith [small z,norm_nonneg (shrink z)]
      let y : Dsk P := ⟨u,a⟩
      refine ⟨(v,y),?_,Prod.ext rfl (radial_shrink z)⟩
      rintro (i|i|i)
      · exact h (Or.inl (Or.inl i))
      · exact (small z).ne ((face_iff P y).mp i)
      · exact h (Or.inl (Or.inr i))

open ProductOperator
lemma coord_thom (q : ℤ) (x : KU P q) :
    coordK (relative (A P)) q.natAbs (thom (A P) compareK pullback multiply q x) =
      res _ _ (graph P q.natAbs) (graph_sub P q.natAbs)
        (boxK _ S (coordK P q.natAbs x) (idx S (RelativeKSpec.mk hopfTriple))) := by
  have u := (pullback_iff (spherePair (A P)) S (qmap P) (on_face P) hopfTriple
    (RelativeKSpec.mk (A P).model.rep)).mpr ⟨_,restriction P,rfl⟩
  unfold thom act
  simp only [coordK,AddEquiv.coe_mk,Equiv.trans_apply,Equiv.apply_symm_apply,boxK_idx,res_idx]
  rw [← u,rightNat concreteLaws functorial,pull_comp]
  rfl


open GluingSpec (collapse)
open PeriodicTheory (pairMaps outside cover pt single_val sphereB hopf smash_box toSmash)

/-- Excision as an equivalence on the reduced group before cube reindexing. -/
lemma excise (U W : Pair.{0}) (f : C(U.space,W.space)) (s : Set.MapsTo f U.sub W.sub)
    (b : Set.BijOn f U.subᶜ W.subᶜ) : Function.Bijective (res U W f s) := by
  obtain ⟨a,h,_,j⟩ := pairMaps U W f s
  let d := IsHomeomorph.homeomorph a.hom (j b).1
  let l := reducedEquiv (A := Products.space U) (B := Products.space W) d a.point_eq
  have e : ⇑(res U W f s) = ⇑l := by
    funext z
    exact Subtype.ext (res_val U W f s a.hom (fun x => (h x).symm) a.point_eq.symm z)
  rw [e]
  exact l.bijective

lemma hopf_eq : idx S (RelativeKSpec.mk hopfTriple) = hopf := by
  have inj : Function.Injective (forgetR (pt sphereB)) := by
    intro x y
    obtain ⟨a,rfl⟩ := (PeriodicTheory.single sphereB).surjective x
    obtain ⟨b,rfl⟩ := (PeriodicTheory.single sphereB).surjective y
    rw [single_val,single_val]
    exact fun h => congrArg _ (Subtype.ext h)
  apply inj
  change forgetR S (idx S (RelativeKSpec.mk hopfTriple)) =
    forgetR (pt sphereB) (PeriodicTheory.single sphereB _)
  rw [forget_idx,forgetK_mk S hopfTriple H.dual trivialS (Gluing.atomRep _) (Gluing.atomRep _),
    single_val]
  rfl

def collapsePair (U : Pair.{0}) : C(U.space,(pt (Products.space U)).space) := collapse U.sub U.closed
lemma collapseSub (U : Pair.{0}) : Set.MapsTo (collapsePair U) U.sub (pt (Products.space U)).sub :=
  fun x h => (spaceModel U).base x h

lemma single_res (U : Pair.{0}) (x : R U) :
    res U (pt (Products.space U)) (collapsePair U) (collapseSub U)
      (PeriodicTheory.single _ x) = x := by
  let W := pt (Products.space U)
  let d := collapse W.sub W.closed
  have e : (Products.space W).point = d (Products.space U).point :=
    ((spaceModel W).base _ rfl).symm
  apply Subtype.ext
  exact (res_val U W (collapsePair U) (collapseSub U) d (fun _ => rfl) e
    (PeriodicTheory.single _ x)).trans (single_val (Products.space U) x)

lemma collapse_bij (U : Pair.{0}) :
    Set.BijOn ((collapsePair U).prodMap (ContinuousMap.id S.space))
      (prod U S).subᶜ (prod (pt (Products.space U)) S).subᶜ := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rintro (i|i)
    · exact outside U (fun j => hx (Or.inl j)) i
    · exact hx (Or.inr i)
  · intro x hx y _ e
    exact Prod.ext (ConnectiveK.collapse_faithful U x.1 y.1 (congrArg Prod.fst e)
      (fun j => hx (Or.inl j))) (congrArg (fun p : (prod (pt (Products.space U)) S).space => p.2) e)
  · rintro ⟨x,y⟩ h
    rcases cover U x with i|⟨z,hz,e⟩
    · exact (h (Or.inl i)).elim
    · exact ⟨(z,y),fun i => i.elim hz (fun j => h (Or.inr j)),Prod.ext e rfl⟩

/-- Transport Bott multiplication on the pointed quotient back to the
relative external product on the original pair. -/
lemma bott_box (U : Pair.{0}) :
    Function.Bijective (fun x : R U => boxK U S x (idx S (RelativeKSpec.mk hopfTriple))) := by
  let X := Products.space U
  let f := (collapsePair U).prodMap (ContinuousMap.id S.space)
  have s : Set.MapsTo f (prod U S).sub (prod (pt X) S).sub :=
    fun _ i => Or.imp (fun j => collapseSub U j) id i
  have a := excise (prod U S) (prod (pt X) S) f s (collapse_bij U)
  have e : (fun x : R U => boxK U S x (idx S (RelativeKSpec.mk hopfTriple))) =
      res (prod U S) (prod (pt X) S) f s ∘ toSmash X := by
    funext x
    have t := boxK_nat U S (pt X) S (collapsePair U) (collapseSub U)
      (ContinuousMap.id _) (fun _ i => i) (PeriodicTheory.single X x) hopf
    rw [res_id,single_res] at t
    rw [Function.comp_apply,smash_box,hopf_eq]
    exact t
  rw [e]
  exact a.comp (toSmash X).bijective

lemma lineCase : LineCase compareK pullback multiply := by
  intro P
  refine ⟨standard P,?_⟩
  intro q
  have b := excise _ _ (graph P q.natAbs) (graph_sub P q.natAbs) (graph_bij P q.natAbs)
  have a := b.comp ((bott_box (cube P q.natAbs)).comp (coordK P q.natAbs).bijective)
  have e : thom (A P) compareK pullback multiply q =
      (coordK (relative (A P)) q.natAbs).symm ∘
      (res _ _ (graph P q.natAbs) (graph_sub P q.natAbs) ∘
        ((fun x => boxK (cube P q.natAbs) S x (idx S (RelativeKSpec.mk hopfTriple))) ∘
          coordK P q.natAbs)) := by
    funext x
    exact (AddEquiv.eq_symm_apply _).mpr (coord_thom P q x)
  rw [show data P _ (standard P) = A P from rfl,e]
  exact (coordK _ _).symm.bijective.comp a

end Line

open ProductOperator
lemma pullClass : PullClass pullback := by
  intro P Q E g G k A B f a ha hi
  refine ⟨KoszulClass.liftDisk a hi,fun _ => rfl,KoszulClass.liftFace a hi,?_⟩
  symm
  apply (pullback_iff (spherePair A) (spherePair B) _ _ B.model.rep _).mpr
  exact ⟨_,KoszulClass.restrictModel a ha hi B.model,KoszulClass.uniqueTriple _ _⟩

/-- TOP-05 3.9. The stabilization argument works for all compact Hausdorff pairs. -/
theorem complexThom : ThomIsoSpec.result := by
  have N : Natural compareK pullback multiply := natural (e := compareK) concreteLaws functorial pullClass
  have I : Iteration compareK pullback multiply := iteration (e := compareK) concreteLaws functorial KoszulClass.productResult
  have D : Independence compareK pullback multiply := independence (e := compareK) concreteLaws functorial Koszul.bundle
  have T := trivial_of_line concreteLaws functorial pullClass I D Line.lineCase
  have b := bij_of_trivial concreteLaws functorial pullClass Koszul.bundle I metrics
    BundleGroup.complement T
  refine ⟨?_,times,compareK,pullback,multiply,tensorRing,concreteLaws,PeriodicTheory.graded,
    iso concreteLaws functorial Products.comparison b,N,D,I⟩
  intro P E
  exact ⟨metrics P E,fun g => ⟨data P E g⟩,
    fun g F h => ((Koszul.bundle E g).2.2.2.2.2 F h).2.1⟩

end IndexGeometry.TOP05.ThomIso
