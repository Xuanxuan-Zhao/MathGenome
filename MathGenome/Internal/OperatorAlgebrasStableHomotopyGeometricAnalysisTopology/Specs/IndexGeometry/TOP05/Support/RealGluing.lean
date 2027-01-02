import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Real
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductOperator

noncomputable section
namespace IndexGeometry.TOP05.RealGluingSpec
open RealSpec
open scoped unitInterval ComplexConjugate TensorProduct
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {t : Action X} {s : Action Y}

def trivial (t : Action X) (n : ℕ) : RealBundle t where
  F _ := { carrier := Fin n → ℂ }
  U _ := Set.univ
  isOpen _ := isOpen_univ
  mem _ := Set.mem_univ _
  put _ _ := LinearMap.id
  get _ _ := LinearMap.id
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl
  changeChart _ _ _ := continuousOn_const
  lift _ := {
    toFun := fun v i => conj (v i)
    map_add' := fun v w => funext fun i => map_add conj (v i) (w i)
    map_smul' := fun c v => funext fun i => map_mul conj c (v i) }
  square _ v := heq_of_eq (funext fun i => star_star (v i))
  continuous _ _ _ := continuousOn_const

structure Map (t : Action X) (s : Action Y) where
  f : C(X,Y)
  eqv : ∀ x, f (t.act x) = s.act (f x)

def pull (E : RealBundle s) (f : Map t s) : RealBundle t where
  F x := E.F (f.f x)
  U i := f.f ⁻¹' E.U (f.f i)
  isOpen i := (E.isOpen _).preimage f.f.continuous
  mem i := E.mem _
  put i x := E.put (f.f i) (f.f x)
  get i x := E.get (f.f i) (f.f x)
  left i x := E.left _ _
  right i x := E.right _ _
  changeChart i j v := (E.changeChart _ _ v).comp f.f.continuous.continuousOn (fun _ h => h)
  lift x := (f.eqv x).symm ▸ E.lift (f.f x)
  square x v := by
    generalize f.eqv (t.act x) = h₂
    generalize f.f (t.act (t.act x)) = z at *
    subst z
    generalize f.eqv x = h₁
    generalize f.f (t.act x) = y at *
    subst y
    exact E.square _ _
  continuous i j v := by
    apply ((E.continuous (f.f i) (f.f j) v).comp f.f.continuous.continuousOn
      (show Set.MapsTo f.f _ _ from fun x h => ⟨h.1, by rw [Set.mem_preimage, ← f.eqv]; exact h.2⟩)).congr
    intro x _
    dsimp only [Function.comp_apply]
    generalize f.eqv x = h
    generalize f.f (t.act x) = y at *
    subst y
    rfl

def times (t : Action X) (s : Action Y) : Action (X × Y) :=
  ⟨Prod.map t.act s.act,t.cont.prodMap s.cont,fun _ => Prod.ext (t.square _) (s.square _)⟩

def fixed (X : Type*) [TopologicalSpace X] : Action X := ⟨id,continuous_id,fun _ => rfl⟩

def cylinder (t : Action X) : Action (X × I) :=
  ⟨fun p => (t.act p.1,p.2), t.cont.comp continuous_fst |>.prodMk continuous_snd,
    fun _ => Prod.ext (t.square _) rfl⟩

def endMap (t : Action X) (a : I) : Map t (cylinder t) :=
  ⟨RelativeKSpec.endpoint X a, fun _ => rfl⟩

def complementType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (t : Action X) (E : RealBundle t), ∃ D n, Nonempty (Iso (directSum E D) (trivial t n))

def homotopyType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (t : Action X) (E : RealBundle (cylinder t)),
    Nonempty (Iso (pull E (endMap t 0)) (pull E (endMap t 1)))

structure Locus (t : Action X) where
  set : Set X
  closed : IsClosed set
  inv : ∀ x ∈ set, t.act x ∈ set

def quotient (A : Locus t) := pairSpace t A.set A.closed A.inv
abbrev K (A : Locus t) := reduced (quotient A)

structure Seam (E F : RealBundle t) (A : Locus t) where
  e : ∀ x : A.set, E.F x.val ≃ₗ[ℂ] F.F x.val
  real : ∀ (x : A.set) v, e ⟨_,A.inv _ x.property⟩ (E.lift x.val v) = F.lift x.val (e x v)
  cont : ∀ i j v, ContinuousOn (fun x : A.set => F.get j x.val (e x (E.put i x.val v)))
    (Subtype.val ⁻¹' (E.U i ∩ F.U j))
  back : ∀ i j v, ContinuousOn (fun x : A.set => E.get j x.val ((e x).symm (F.put i x.val v)))
    (Subtype.val ⁻¹' (F.U i ∩ E.U j))

structure Morph (E F : RealBundle t) where
  m : ∀ x, E.F x →ₗ[ℂ] F.F x
  real : ∀ x v, m (t.act x) (E.lift x v) = F.lift x (m x v)
  cont : ∀ i j v, ContinuousOn (fun x => F.get j x (m x (E.put i x v))) (E.U i ∩ F.U j)

def extensionType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} (A : Locus t) (E F : RealBundle t) (a : Seam E F A),
    ∃ (m : Morph E F) (U : Set X), A.set ⊆ U ∧ IsOpen U ∧ Set.MapsTo t.act U U ∧
      (∀ x ∈ U, Function.Bijective (m.m x)) ∧ ∀ (x : A.set) v, m.m x.val v = a.e x v

structure Triple (A : Locus t) where
  E : RealBundle t
  F : RealBundle t
  a : Seam E F A

variable {A : Locus t}
def plus (a b : Triple A) : Triple A where
  E := directSum a.E b.E
  F := directSum a.F b.F
  a := {
    e := fun x => (a.a.e x).prodCongr (b.a.e x)
    real := fun x v => Prod.ext (a.a.real x v.1) (b.a.real x v.2)
    cont := fun i j v =>
      ((a.a.cont i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
        ((b.a.cont i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩))
    back := fun i j v =>
      ((a.a.back i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
        ((b.a.back i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩)) }

def neutral (A : Locus t) (E : RealBundle t) : Triple A :=
  ⟨E,E,fun _ => LinearEquiv.refl ℂ _,fun _ _ => rfl,
    fun i j v => (E.changeChart i j v).comp continuous_subtype_val.continuousOn (fun _ h => h),
    fun i j v => (E.changeChart i j v).comp continuous_subtype_val.continuousOn (fun _ h => h)⟩

def Restricts {B : Locus s} (a : Triple A) (b : Triple B) (f : Map t s)
    (h : Set.MapsTo f.f A.set B.set) : Prop :=
  ∃ (l : Iso a.E (pull b.E f)) (r : Iso a.F (pull b.F f)),
    ∀ (x : A.set) v, r.e x.val (a.a.e x v) =
      b.a.e ⟨_,h x.property⟩ (l.e x.val v)

def cyl (A : Locus t) : Locus (cylinder t) :=
  ⟨Prod.fst ⁻¹' A.set,A.closed.preimage continuous_fst, fun _ h => A.inv _ h⟩

inductive Rel : Triple A → Triple A → Prop
  | iso {a b} : Restricts a b ⟨ContinuousMap.id X,fun _ => rfl⟩ (fun _ h => h) → Rel a b
  | path {a b} (c : Triple (cyl A)) :
      Restricts a c (endMap t 0) (fun _ h => h) →
      Restricts b c (endMap t 1) (fun _ h => h) → Rel a b
  | stabilize (a : Triple A) (D : RealBundle t) : Rel a (plus a (neutral A D))
  | refl (a) : Rel a a
  | symm {a b} : Rel a b → Rel b a
  | trans {a b c} : Rel a b → Rel b c → Rel a c
  | add {a b c d} : Rel a b → Rel c d → Rel (plus a c) (plus b d)

open JointGeometry.Spectra.Specs in
def collapseMap (A : Locus t) : Map t (quotient A).action := by
  classical
  unfold quotient pairSpace
  by_cases h : A.set.Nonempty
  · rw [dif_pos h]
    exact ⟨⟨Quot.mk (collapseRel (· ∈ A.set)),continuous_quot_mk⟩,fun _ => rfl⟩
  · rw [dif_neg h]
    exact ⟨⟨Sum.inl,continuous_inl⟩,fun _ => rfl⟩

def Descends (a : Triple A) (G : RealBundle (quotient A).action) (n : ℕ) : Prop :=
  ∃ D : RealBundle t,
    let b := plus a (neutral A D)
    ∃ (l : Iso b.E (pull G (collapseMap A))) (r : Iso b.F (trivial t n))
      (e : (Fin n → ℂ) ≃ₗ[ℂ] G.F (quotient A).base.point),
      (∀ v, HEq (G.lift _ (e v)) (e (fun i => conj (v i)))) ∧
      ∀ (x : A.set) v, HEq (l.e x.val v) (e (r.e x.val (b.a.e x v)))

def Pulls (f : Map t s) (r : KR0 s →+ KR0 t) :=
  ∀ E, r (ofBundle s E) = ofBundle t (pull E f)

structure Classification (A : Locus t) where
  cl : Triple A → K A
  onto : Function.Surjective cl
  eq : ∀ a b, cl a = cl b ↔ Rel a b
  sum : ∀ a b, cl (plus a b) = cl a + cl b
  descent : ∀ a z, cl a = z ↔ ∃ G n, Descends a G n ∧
    z.val = ofBundle _ G - ofBundle _ (trivial (quotient A).action n)
  forget : ∃ r, Pulls (collapseMap A) r ∧
    ∀ a, r (cl a).val = ofBundle t a.E - ofBundle t a.F

def gluingType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} (A : Locus t), Nonempty (Classification A)

abbrev susp (P : Pointed.{u}) := smashSpace P (sphere fixedLine)
abbrev neg (n : ℕ) (P : Pointed.{u}) := susp^[n] P

structure Arrow (P Q : Pointed.{u}) extends Map P.action Q.action where
  pt : f P.base.point = Q.base.point

variable {P Q : Pointed.{u}}

def smashPt (P : Pointed.{u}) (x : P.base) (z : OnePoint ℝ) : (susp P).base :=
  Quot.mk _ (x,z)

def Lifted (i : Arrow P Q) (j : Arrow (susp P) (susp Q)) : Prop :=
  ∀ x z, j.f (smashPt P x z) = smashPt Q (i.f x) z

def Iterated (i : Arrow P Q) : (n : ℕ) → Arrow (neg n P) (neg n Q) → Prop
  | 0, j => j = i
  | n+1, j => by
    unfold neg at j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at j
    exact ∃ k, Iterated i n k ∧ Lifted k j

def Induces (i : Arrow P Q) (r : reduced Q →+ reduced P) : Prop :=
  ∃ p, Pulls i.toMap p ∧ ∀ a, (r a).val = p a.val

def subAction (A : Locus t) : Action A.set :=
  ⟨fun x => ⟨_,A.inv _ x.property⟩,
    (t.cont.comp continuous_subtype_val).subtype_mk _, fun x => Subtype.ext (t.square x.val)⟩

def added (t : Action X) := quotient (t := t) ⟨∅,isClosed_empty,fun _ h => h.elim⟩

def ins (t : Action X) : Map t (added t).action :=
  collapseMap (t := t) ⟨∅,isClosed_empty,fun _ h => h.elim⟩

structure LoopParam where
  γ : C(I,OnePoint ℝ)
  start : γ 0 = OnePoint.infty
  stop : γ 1 = OnePoint.infty
  interior : Set.BijOn γ (Set.Ioo 0 1) {OnePoint.infty}ᶜ

/-- A frame for the pullback to the cut cylinder. -/
structure Cut (P : Pointed.{u}) (c : LoopParam) extends
    Map (cylinder P.action) (susp P).action where
  formula : ∀ x r, f (x,r) = smashPt P x (c.γ r)

/-- A normalized automorphism on P represents the suspension class by
clutching, and the boundary class by descent along the same seam. -/
def Boundary {R : Pointed.{u}} (i : Arrow P Q) (q : Arrow Q R)
    (c : LoopParam) (d : reduced (susp P) →+ reduced R) : Prop :=
  ∃ cut : Cut P c,
    ∀ z w, d z = w ↔ ∃ (n : ℕ) (g : Iso (trivial P.action n) (trivial P.action n))
      (H : RealBundle (susp P).action) (G : RealBundle R.action)
      (l : Iso (trivial (cylinder P.action) n) (pull H cut.toMap))
      (k : Iso (trivial Q.action n) (pull G q.toMap)),
      (∀ v, g.e P.base.point v = v) ∧
      (∀ x v, HEq (l.e (x,1) v) (l.e (x,0) (g.e x v))) ∧
      (∀ x v, HEq (l.e (x,0) v) (l.e (P.base.point,0) v)) ∧
      (∀ x v, HEq (k.e (i.f x) v) (k.e Q.base.point (g.e x v))) ∧
      z.val = ofBundle _ H - ofBundle _ (trivial _ n) ∧
      w.val = ofBundle _ G - ofBundle _ (trivial _ n)

def exactType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} (A : Locus t),
    let D := added (subAction A)
    let B := added t
    let R := quotient A
    ∃ (i : Arrow D B) (q : Arrow B R) (c : LoopParam),
      (∀ x : A.set, i.f ((ins _).f x) = (ins t).f x.val) ∧
      (∀ x, q.f ((ins t).f x) = (collapseMap A).f x) ∧
      ∀ n : ℕ, ∃ (j : Arrow (neg n D) (neg n B)) (p : Arrow (neg n B) (neg n R))
        (k : Arrow (susp (neg n D)) (susp (neg n B)))
        (r : reduced (neg n B) →+ reduced (neg n D))
        (f : reduced (neg n R) →+ reduced (neg n B))
        (a : reduced (susp (neg n B)) →+ reduced (susp (neg n D)))
        (d : reduced (susp (neg n D)) →+ reduced (neg n R)),
        Iterated i n j ∧ Iterated q n p ∧ Lifted j k ∧ Induces j r ∧ Induces p f ∧
        Induces k a ∧ Boundary j p c d ∧ Function.Exact a d ∧ Function.Exact d f ∧
        Function.Exact f r

structure Metric (E : RealBundle t) where
  h : ∀ x, E.F x →ₛₗ[starRingEnd ℂ] E.F x →ₗ[ℂ] ℂ
  symm : ∀ x v w, h x v w = conj (h x w v)
  pos : ∀ x v, v ≠ 0 → 0 < (h x v v).re
  real : ∀ x v w, h (t.act x) (E.lift x v) (E.lift x w) = conj (h x v w)
  cont : ∀ i v w, ContinuousOn (fun x => h x (E.put i x v) (E.put i x w)) (E.U i)

structure Odd (a : Triple A) where
  up : Morph a.E a.F
  down : Morph a.F a.E
  g : Metric a.E
  k : Metric a.F
  adj : ∀ x v w, k.h x (up.m x v) w = g.h x v (down.m x w)
  ext : ∀ (x : A.set) v, up.m x.val v = a.a.e x v

structure Box (E : RealBundle t) (G : RealBundle s) where
  bundle : RealBundle (times t s)
  e : ∀ x y, (E.F x ⊗[ℂ] G.F y) ≃ₗ[ℂ] bundle.F (x,y)
  real : ∀ x y v w, bundle.lift (x,y) (e x y (v ⊗ₜ[ℂ] w)) =
    e (t.act x) (s.act y) (E.lift x v ⊗ₜ[ℂ] G.lift y w)
  cont : ∀ i j k v w, ContinuousOn (fun p : X × Y =>
    bundle.get k p (e p.1 p.2 (E.put i p.1 v ⊗ₜ[ℂ] G.put j p.2 w)))
      ((E.U i ×ˢ G.U j) ∩ bundle.U k)

variable {B : Locus s}

def union (A : Locus t) (B : Locus s) : Locus (times t s) :=
  ⟨ProductSpec.boundary A.set B.set,
    (A.closed.preimage continuous_fst).union (B.closed.preimage continuous_snd),
    fun _ h => Or.imp (A.inv _) (B.inv _) h⟩

structure Blocks (a : Triple A) (b : Triple B) where
  eg : Box a.E b.E
  fh : Box a.F b.F
  fg : Box a.F b.E
  eh : Box a.E b.F

variable {a : Triple A} {b : Triple B}

abbrev ProductSeam (L : Blocks a b) :=
  Seam (directSum L.eg.bundle L.fh.bundle) (directSum L.fg.bundle L.eh.bundle) (union A B)

def Computes (d : Odd a) (k : Odd b) (L : Blocks a b) (m : ProductSeam L) : Prop :=
  ∀ (p : (union A B).set) v w,
    let x := p.val.1
    let y := p.val.2
    m.e p (L.eg.e x y v,L.fh.e x y w) =
      (L.fg.e x y (TensorProduct.map (d.up.m x) LinearMap.id v -
        TensorProduct.map LinearMap.id (k.down.m y) w),
       L.eh.e x y (TensorProduct.map LinearMap.id (k.up.m y) v +
        TensorProduct.map (d.down.m x) LinearMap.id w))

def productType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
    {t : Action X} {s : Action Y} (A : Locus t) (B : Locus s),
    ∃ (l : Classification A) (r : Classification B) (p : Classification (union A B))
      (m : K A →+ K B →+ K (union A B)),
      ∀ (a : Triple A) (b : Triple B),
      Nonempty (Odd a) ∧ Nonempty (Odd b) ∧ Nonempty (Blocks a b) ∧
      ∀ (d : Odd a) (k : Odd b) (L : Blocks a b),
        (∃ f, Computes d k L f) ∧ ∀ f, Computes d k L f →
          m (l.cl a) (r.cl b) = p.cl ⟨_,_,f⟩

/-- A real form with its subbundle topology and complexification map. -/
structure Form (V : PlaneBundle ℝ X) (E : RealBundle (fixed X)) where
  j : ∀ x, V.Fiber x →ₗ[ℝ] E.F x
  fixed_iff : ∀ x v, E.lift x v = v ↔ ∃ w, j x w = v
  decomp : ∀ x, Function.Bijective (fun p : V.Fiber x × V.Fiber x =>
    j x p.1 + Complex.I • j x p.2)
  topology : ∀ {T : Type u} [TopologicalSpace T] (f : C(T,X)) (v : ∀ a, V.Fiber (f a)),
    Continuous (fun a => V.point (f a) (v a)) ↔
      ∀ i, ContinuousOn (fun a => E.get i (f a) (j (f a) (v a))) (f ⁻¹' E.U i)

def fixedType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    (∀ E : RealBundle (fixed X), ∃ V, Nonempty (Form V E)) ∧
    (∀ V : PlaneBundle ℝ X, ∃ E, Nonempty (Form V E)) ∧
    (∀ V W E F, Form V E → Form W F →
      (Nonempty (PlaneBundle.Iso (𝕜 := ℝ) (X := X) V W) ↔ Nonempty (Iso E F))) ∧
    ∃ c : BundleKSpec.KO0 X ≃+ KR0 (fixed X),
      (∀ V E, Form V E → c (BundleKSpec.ofBundle V) = ofBundle _ E) ∧
      (∀ x z, rankAt _ x (c z) = BundleKSpec.rankAt ℝ x z) ∧
      ∀ V W E F, Form V E → Form W F →
        ∃ L : Box E F, Nonempty (Form (V.tensor W)
          (pull L.bundle (show Map (fixed X) (times (fixed X) (fixed X)) from
            ⟨⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩,fun _ => rfl⟩)))

end IndexGeometry.TOP05.RealGluingSpec
