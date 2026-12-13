import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhDiagrams
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhOpen
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhPeriod
import Mathlib.RingTheory.PowerSeries.Log

noncomputable section
namespace GeoVolumeTwo.DOP04
open AnalyticD CategoryTheory RhBlocks RhPeriod Module RH
set_option backward.isDefEq.respectTransparency false

abbrev I := Option Index
def multiplier (α : Index) := Complex.exp (-τ * α.val)

def near (D : Diagram) : I → Vec
  | none => D.U
  | some α => D.V α

def van (D : Diagram) : I → Vec
  | none => D.W
  | some α => D.V α

def can (D : Diagram) : ∀ i, near D i →ₗ[ℂ] van D i
  | none => D.a
  | some _ => LinearMap.id

def vary (D : Diagram) : ∀ i, van D i →ₗ[ℂ] near D i
  | none => variation D
  | some α => (multiplier α • T (D.N α) - 1 : End ℂ (D.V α))

structure SumChart (F : I → Vec) (X : Vec) where
  inc : ∀ i, F i →ₗ[ℂ] X
  inj : ∀ i, Function.Injective (inc i)
  lift : ∀ (Y : Vec) (g : ∀ i, F i →ₗ[ℂ] Y),
    ∃! f : X →ₗ[ℂ] Y, ∀ i x, f (inc i x) = g i x

structure Gluing (D : Diagram) (A : Disks.Diagram) where
  n : SumChart (near D) A.near
  w : SumChart (van D) A.van
  c : ∀ i x, A.c (n.inc i x) = w.inc i (can D i x)
  v : ∀ i x, A.v (w.inc i x) = n.inc i (vary D i x)

variable {D B : Diagram} {A C : Disks.Diagram}
def nmap (g : Arrow D B) : ∀ i, near D i →ₗ[ℂ] near B i
  | none => g.u
  | some α => g.v α

def wmap (g : Arrow D B) : ∀ i, van D i →ₗ[ℂ] van B i
  | none => g.w
  | some α => g.v α

def Agrees (p : Gluing D A) (q : Gluing B C) (g : Arrow D B) (f : Disks.Arrow A C) : Prop :=
  (∀ i x, f.u (p.n.inc i x) = q.n.inc i (nmap g i x)) ∧
  ∀ i x, f.w (p.w.inc i x) = q.w.inc i (wmap g i x)

/-- Horizontal frame on the logarithmic cover for a residue α + N. -/
def solution {X : Vec} (α : ℂ) (N : End ℂ X) (z : ℂ) : End ℂ X :=
  Complex.exp (-z * α) • RhPeriod.E N (-z)

def Flow : Prop :=
  ∀ (X : Vec) (α : ℂ) (N : End ℂ X), IsNilpotent N →
    solution (X := X) α N 0 = 1 ∧
    (∀ z, IsUnit (solution (X := X) α N z)) ∧
    ∀ (x : X) (l : Dual ℂ X) z,
      HasDerivAt (fun t => l (solution (X := X) α N t x))
        (l (solution (X := X) α N z (-(α • x + N x)))) z

def Transport (p : Gluing D A) : Prop :=
  (∀ x : D.U, (Disks.mon A).hom (p.n.inc none x) =
    p.n.inc none (solution (X := D.U) 0 (D.b.comp D.a) τ x)) ∧
  (∀ (α : Index) (x : D.V α), (Disks.mon A).hom (p.n.inc (some α) x) =
    p.n.inc (some α) (solution (X := D.V α) α.val (D.N α) τ x)) ∧
  ∀ w : D.W, ∃ y : D.U,
    Period (D.b.comp D.a) (twist (D.b.comp D.a) (fun _ => D.b w)) y ∧
    A.v (p.w.inc none w) = p.n.inc none y

open TopologicalSpace Opposite HomologicalComplex CochainComplex HomComplex Limits Recollement
open scoped Classical
set_option backward.defeqAttrib.useBackward true

/-- Use the same disk for the Čech representatives and the homotopies
on the mapping cocones. The log coordinate is based at log 1 = 0. -/
abbrev ball := (⟨Metric.ball (0 : ℂ) (Real.exp 0),Metric.isOpen_ball⟩ : Opens Rh.line)
abbrev deleted := (Opens.map Rh.j).obj ball
abbrev sector (a b : ℝ) : Set Rh.torus :=
  (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Rh.torus)) ''
    {z | z.re < 0 ∧ a < z.im ∧ z.im < b}

structure Atlas where
  left : Opens Rh.torus
  right : Opens Rh.torus
  up : Opens Rh.torus
  down : Opens Rh.torus
  a : left.carrier = sector 0 (2*Real.pi)
  b : right.carrier = sector (-Real.pi) Real.pi
  u : up.carrier = sector 0 Real.pi
  v : down.carrier = sector (-Real.pi) 0
  i : left ≤ deleted
  j : right ≤ deleted
  ul : up ≤ left
  ur : up ≤ right
  dl : down ≤ left
  dr : down ≤ right

variable (K : Atlas)
abbrev Pair (F : Sh Rh.torus) := Sec F K.left × Sec F K.right
abbrev cutPair (F : Sh Rh.torus) (y : Sec F deleted) : Pair K F :=
  (restrict F K.i y,restrict F K.j y)
abbrev mapPair {F G : Sh Rh.torus} (f : F ⟶ G) (x : Pair K F) : Pair K G :=
  (f.hom.app (op K.left) x.1,f.hom.app (op K.right) x.2)
abbrev toGerm (F : Sh Rh.torus) := TopCat.Presheaf.germ
  ((TopCat.Presheaf.pushforward Vec Rh.j).obj F.obj) ball (0 : ℂ)
  (Metric.mem_ball_self (Real.exp_pos _))

/-- The splitting σ used to pass from the horizontal Čech cocycle
to a section of the injective resolution is retained for use on arrows. -/
structure Lift (M : Disks.Model A) where
  bound : M.R.I.IsStrictlyGE (-1)
  l : Sec M.L.val K.left ≃ₗ[ℂ] Rh.fiber M.L
  r : Sec M.L.val K.right ≃ₗ[ℂ] Rh.fiber M.L
  u : Sec M.L.val K.up ≃ₗ[ℂ] Rh.fiber M.L
  v : Sec M.L.val K.down ≃ₗ[ℂ] Rh.fiber M.L
  based : ∃ (O : Opens Rh.torus) (i : K.right ≤ O) (h : Rh.base ∈ O),
    O.carrier = RhPeriod.cut (-Real.pi) Real.pi ∧
    ∀ y, r (restrict M.L.val i y) = TopCat.Presheaf.germ M.L.val.obj O Rh.base h y
  transition : ∀ x y,
    (u (restrict M.L.val K.ur y - restrict M.L.val K.ul x),
     v (restrict M.L.val K.dl x - restrict M.L.val K.dr y)) =
    (r y - l x, M.T.hom (l x) - r y)
  σ : A.van →ₗ[ℂ] Pair K (M.R.I.X (-1))
  lower : A.near →ₗ[ℂ] Sec (M.R.I.X (-1)) deleted
  upper : A.van →ₗ[ℂ] Sec (M.R.I.X 0) deleted
  edge : ∀ w,
    (restrict _ K.ur (σ w).2 - restrict _ K.ul (σ w).1,
     restrict _ K.dl (σ w).1 - restrict _ K.dr (σ w).2) =
    ((augment M.R).hom.app (op K.up) (u.symm 0),
     (augment M.R).hom.app (op K.down) (v.symm (M.e.inv (A.v w))))
  degreeNeg : ∀ x, cutPair K _ (lower x) =
    mapPair K (augment M.R) (l.symm (M.e.inv x),r.symm (M.e.inv x)) - σ (A.c x)
  degreeZero : ∀ w, cutPair K _ (upper w) = -mapPair K (M.R.I.d (-1) 0) (σ w)
  first : ∀ x, M.s.f (-1) ((doubleXIso₀ A.c Rh.step).inv x) = toGerm _ (lower x)
  second : ∀ w, M.s.f 0 ((doubleXIso₁ A.c Rh.step (by decide)).inv w) = toGerm _ (upper w)

variable {K}
abbrev before {J : Type*} [Category* J] [Preadditive J]
    {X Y Z : CochainComplex J ℤ} (f : X ⟶ Y) (k : Cochain Y Z (-1)) :=
  (Cochain.ofHom f).comp k (zero_add _)

/-- The actual morphism of the homotopy pullbacks. In degree zero
the primitive on the log charts commutes with the weight maps. Thus
the remaining homotopy is precisely the difference of the two splittings. -/
def Induced {M : Disks.Model A} {N : Disks.Model C}
    (m : Lift K M) (n : Lift K N) (a : Disks.Arrow A C)
    (p : DerivedCategory.Q.obj (Disks.total M) ⟶ DerivedCategory.Q.obj (Disks.total N)) : Prop :=
  ∃ (f : M.L.val ⟶ N.L.val) (g : M.R.I ⟶ N.R.I)
    (t : double A.c Rh.step ⟶ double C.c Rh.step)
    (h : Cochain (double A.c Rh.step) (atZero.obj (push.obj N.R.I)) (-1))
    (b : Disks.total M ⟶ Disks.total N),
    Rh.action (L := M.L) (M := N.L) f ≫ N.e.hom = M.e.hom ≫ a.u ∧
    (∀ x, n.l (f.hom.app (op K.left) x) = Rh.action (L := M.L) (M := N.L) f (m.l x)) ∧
    (∀ x, n.r (f.hom.app (op K.right) x) = Rh.action (L := M.L) (M := N.L) f (m.r x)) ∧
    DerivedCategory.Q.map M.R.aug ≫ DerivedCategory.Q.map g =
      DerivedCategory.Q.map (Rh.single.map f) ≫ DerivedCategory.Q.map N.R.aug ∧
    augment M.R ≫ g.f (-1) = f ≫ augment N.R ∧
    Disks.Components t a.u a.w ∧
    (∀ w, ∃ y : Sec (N.R.I.X (-1)) deleted,
      cutPair K _ y = n.σ (a.w w) - mapPair K (g.f (-1)) (m.σ w) ∧
      h.v 0 (-1) (by decide) ((doubleXIso₁ A.c Rh.step (by decide)).inv w) = toGerm _ y) ∧
    b ≫ mappingCocone.fst _ = mappingCocone.fst _ ≫ biprod.map (push.map g) (sky.map t) ∧
    before b (mappingCocone.snd _) =
      (mappingCocone.snd (Recollement.diff _ _ M.s)).comp
        (Cochain.ofHom (sky.map (atZero.map (push.map g)))) (add_zero _) +
      before (mappingCocone.fst (Recollement.diff _ _ M.s)) (-before biprod.snd (h.map Zp)) ∧
    p = DerivedCategory.Q.map b

def primitive (D : Diagram) (z : ℂ) (w : D.W) :=
  -P (D.b.comp D.a) (-z) (D.b w)

/-- Compare the central representatives of Spencer with the Čech
cochains entering Lift. The restricted one-form is b(w) dt. -/
def Restricts (q : Gluing D A) (M : Disks.Model A) : Prop :=
  let N := D.b.comp D.a
  let i := fun x => M.e.inv (q.n.inc none x)
  let j := fun w => M.e.inv (A.v (q.w.inc none w))
  (∀ z x, RhPeriod.E N (-z) x + primitive D z (D.a x) = x) ∧
  (∀ z w (l : Dual ℂ D.U), HasDerivAt (fun t => l (primitive D t w))
    (l (D.b w - N (primitive D z w))) z) ∧
  (∀ z w, i (primitive D z w - primitive D (z+τ) w) =
    i (RhPeriod.E N (-z) (variation D w)) ∧ j w = i (variation D w)) ∧
  (∀ x, M.T.hom (i x) = i (T N x)) ∧
  ∀ α x, M.T.hom (M.e.inv (q.n.inc (some α) x)) =
    M.e.inv (q.n.inc (some α) (solution (X := D.V α) α.val (D.N α) τ x))

/-- Graph of the shifted analytic Spencer differential, on Taylor
series together with the finite principal part. -/
def Spencer (D : Diagram) (x y : RhStalk.Sections D.U D.W) : Prop :=
  y.2 0 = D.a (x.1.val 0) ∧
  (∀ n : ℕ, y.1.val n = ((n:ℂ)+1) • x.1.val (n+1) + D.b (D.a (x.1.val (n+1)))) ∧
  ∀ n : ℕ, y.2 (n+1) = (-(n:ℂ)-1) • x.2 n + D.a (D.b (x.2 n))

def AnalyticMap (k : Arrow D B) : Prop :=
  (∀ z w, k.u (primitive D z w) = primitive B z (k.w w)) ∧
  (∀ z x, k.u (RhPeriod.E (D.b.comp D.a) z x) = RhPeriod.E (B.b.comp B.a) z (k.u x)) ∧
  (∀ α z x, k.v α (solution (X := D.V α) α.val (D.N α) z x) =
    solution (X := B.V α) α.val (B.N α) z (k.v α x)) ∧
  ∃ s : RhStalk.Sections D.U D.W →ₗ[ℂ] RhStalk.Sections B.U B.W,
    (∀ y n, (s y).1.val n = k.u (y.1.val n)) ∧
    (∀ y n, (s y).2 n = k.w (y.2 n)) ∧
    (∀ x y, Spencer D x y → Spencer B (s x) (s y)) ∧
    (∀ w, s (0,Finsupp.single 0 w) = (0,Finsupp.single 0 (k.w w))) ∧
    ∀ x, B.b ((s x).2 0) = k.u (D.b (x.2 0))
/-- Central summand and contractible complement of the analytic stalk.
The indicated inclusion is used before restricting to the two charts. -/
def Reduced (D : Diagram) : Prop :=
  ∃ (c : D.U →ₗ[ℂ] RhStalk.Germ D.U)
    (d : End ℂ (RhStalk.Sections D.U D.W)),
    (∀ x, (c x).val 0 = x ∧ ∀ n : ℕ, (c x).val (n+1) = 0) ∧
    (∀ x, Spencer D x (d x)) ∧
    (∀ x, d (c x,0) = (0,Finsupp.single 0 (D.a x))) ∧
    ∀ y : RhStalk.Sections D.U D.W, y.2 0 = 0 → ∃! x : RhStalk.Sections D.U D.W, x.1.val 0 = 0 ∧ d x = y

/-- On the punctured log charts the inclusion of horizontal
sections resolves the analytic differential. -/
def LocalExact (D : Diagram) : Prop :=
  let N := D.b.comp D.a
  (∀ (s : Set ℂ), IsOpen s → IsPreconnected s → ∀ a ∈ s, ∀ f : ℂ → D.U,
    (∀ z ∈ s, ∀ l : Dual ℂ D.U, HasDerivAt (fun t => l (f t)) (l (-N (f z))) z) →
    ∃! x, ∀ z ∈ s, f z = RhPeriod.E N (-z) x) ∧
  ∀ (a : ℂ) (r : ℝ) (v : ℂ → D.U),
    (∀ z ∈ Metric.ball a r, ∃ w, ∀ l : Dual ℂ D.U, HasDerivAt (fun t => l (v t)) (l w) z) →
    ∃ f : ℂ → D.U, ∀ z ∈ Metric.ball a r, ∀ l : Dual ℂ D.U,
      HasDerivAt (fun t => l (f t)) (l (v z - N (f z))) z



namespace BoundaryDR
/- On each logarithmic strip retain horizontal sections and primitives of
constant logarithmic forms in the integral block. A section with initial
value x and covariant derivative y has the following expression. -/
def value (D : Diagram) (z : ℂ) (x y : D.U) :=
  RhPeriod.E (D.b.comp D.a) (-z) x - P (D.b.comp D.a) (-z) y

def Strip (D : Diagram) : Prop :=
  let N := D.b.comp D.a
  (∀ z x y (l : Dual ℂ D.U), HasDerivAt (fun t => l (value D t x y))
    (l (y - N (value D z x y))) z) ∧
  (∀ z x y, value D (z+τ) x y = value D z (T N x - Q N y) y) ∧
  (∀ z x, value D z x (N x) = x) ∧
  ∀ z x, value D z x 0 = RhPeriod.E N (-z) x

open RhStalk
/-- The two actual tensors with scalar 1, their Spencer differential,
and their images after inverting the coordinate. -/
def Representatives (D : Diagram) : Prop :=
  ∃ Z Δ o p q, TaylorChart Z Δ ∧ Taylor (fun _ => 1) o ∧
    AtZero D.U D.W D.a D.b Z Δ p q ∧
    (∀ x, (p o x).1.val 0 = x ∧ (∀ n : ℕ, (p o x).1.val (n+1) = 0) ∧
      (p o x).2 = 0 ∧ Spencer D (p o x) (q 0 o (D.a x))) ∧
    (∀ w, q 0 o w = (0,Finsupp.single 0 w)) ∧
    let loc : Sections D.U D.W →ₗ[ℂ] Sections D.U D.U :=
      LinearMap.prodMap LinearMap.id (Finsupp.mapRange.linearMap D.b)
    (∀ x z, value D z x (D.b (D.a x)) = (loc (p o x)).1.val 0) ∧
    ∀ w, loc (q 0 o w) = (0,Finsupp.single 0 (D.b w))

abbrev two (V : Vec) := ModuleCat.of ℂ (V × V)
abbrev space (D : Diagram) (M : Disks.Model A) :=
  ModuleCat.of ℂ ((Rh.fiber M.L × Rh.fiber M.L) × (D.U × D.U))
variable (q : Gluing D A) (M : Disks.Model A)
abbrev iota := M.e.inv.hom.comp (q.n.inc none)
def edge : two (Rh.fiber M.L) ⟶ two (Rh.fiber M.L) :=
  ModuleCat.ofHom ((LinearMap.snd ℂ (Rh.fiber M.L) (Rh.fiber M.L) - LinearMap.fst ℂ (Rh.fiber M.L) (Rh.fiber M.L)).prod
    (M.T.hom.hom.comp (LinearMap.fst ℂ (Rh.fiber M.L) (Rh.fiber M.L)) - LinearMap.snd ℂ (Rh.fiber M.L) (Rh.fiber M.L)))

/-- Good truncation in degree zero. A cocycle consists of two forms
and an edge section whose derivative is their Čech difference, so only
the initial values of that edge section remain free. -/
def jump : (D.U × D.U) →ₗ[ℂ] (Rh.fiber M.L × Rh.fiber M.L) :=
  (0 : (D.U × D.U) →ₗ[ℂ] Rh.fiber M.L).prod
    ((iota q M).comp ((Q (D.b.comp D.a)).comp (LinearMap.fst ℂ _ _)))
abbrev fst (D : Diagram) (M : Disks.Model A) : space D M ⟶ two (Rh.fiber M.L) :=
  ModuleCat.ofHom (LinearMap.fst ℂ _ _)
abbrev forms (D : Diagram) (M : Disks.Model A) : space D M →ₗ[ℂ] (D.U × D.U) :=
  LinearMap.snd ℂ _ _
def differential : space D M ⟶ space D M :=
  ModuleCat.ofHom (((edge M).hom.comp (fst D M).hom - (jump q M).comp (forms D M)).prod
    (forms D M))
def retract : space D M ⟶ two (Rh.fiber M.L) :=
  ModuleCat.ofHom ((fst D M).hom + (jump q M).comp (forms D M))
def includeFlat (D : Diagram) (M : Disks.Model A) : two (Rh.fiber M.L) ⟶ space D M :=
  ModuleCat.ofHom (LinearMap.inl ℂ _ _)
def sectionMap : D.U ⟶ space D M :=
  ModuleCat.ofHom (((iota q M).prod (iota q M)).prod
    ((D.b.comp D.a).prod (D.b.comp D.a)))
def formMap (D : Diagram) (M : Disks.Model A) : D.W ⟶ space D M :=
  ModuleCat.ofHom ((0 : D.W →ₗ[ℂ] (Rh.fiber M.L × Rh.fiber M.L)).prod (D.b.prod D.b))
abbrev cx {V W : Vec} (d : V ⟶ W) := double d Rh.step

/-- Restriction to the two charts before horizontal reduction. The map
to the derived boundary is the one obtained by augmenting horizontal
Čech cochains, with the very same splittings as on the cones. -/
def Comparison {K : Atlas} (m : Lift K M) : Prop :=
  Strip D ∧ Representatives D ∧
  ∃ (r : cx (ModuleCat.ofHom D.a) ⟶ cx (differential q M))
    (j : cx (ModuleCat.ofHom D.a) ⟶ cx A.c)
    (inc : cx (edge M) ⟶ cx (differential q M))
    (π : cx (differential q M) ⟶ cx (edge M))
    (u : cx (edge M) ⟶ atZero.obj (push.obj M.R.I)),
    Disks.Components r (sectionMap q M) (formMap D M) ∧
    Disks.Components j (ModuleCat.ofHom (q.n.inc none)) (ModuleCat.ofHom (q.w.inc none)) ∧
    QuasiIso j ∧
    Disks.Components inc (includeFlat D M) (includeFlat D M) ∧
    Disks.Components π (fst D M) (retract q M) ∧
    inc ≫ π = 𝟙 _ ∧ Nonempty (Homotopy (𝟙 _) (π ≫ inc)) ∧
    QuasiIso u ∧
    (∃ σ : two (Rh.fiber M.L) →ₗ[ℂ] Pair K (M.R.I.X (-1)),
      (∀ w, σ (0,M.e.inv (A.v w)) = m.σ w) ∧
      (∀ y, (restrict _ K.ur (σ y).2 - restrict _ K.ul (σ y).1,
        restrict _ K.dl (σ y).1 - restrict _ K.dr (σ y).2) =
        ((augment M.R).hom.app (op K.up) (m.u.symm y.1),
         (augment M.R).hom.app (op K.down) (m.v.symm y.2))) ∧
      (∀ x, ∃ a, cutPair K _ a =
        mapPair K (augment M.R) (m.l.symm x.1,m.r.symm x.2) - σ (edge M x) ∧
        u.f (-1) ((doubleXIso₀ (edge M) Rh.step).inv x) = toGerm _ a) ∧
      ∀ y, ∃ b, cutPair K _ b = -mapPair K (M.R.I.d (-1) 0) (σ y) ∧
        u.f 0 ((doubleXIso₁ (edge M) Rh.step (by decide)).inv y) = toGerm _ b) ∧
    r ≫ π ≫ u = j ≫ M.s


/-- The action on the two logarithmic charts. In both degrees the
second coordinate is the pair of Spencer forms. In degree zero the
first coordinate is the pair of edge values. -/
def across (N : Disks.Model C) (k : Arrow D B) (a : Disks.Arrow A C) :
    space D M ⟶ space B N :=
  let f := (M.e.hom ≫ a.u ≫ N.e.inv).hom
  ModuleCat.ofHom ((f.prodMap f).prodMap (k.u.prodMap k.u))

def Natural (q' : Gluing B C) (N : Disks.Model C) (k : Arrow D B)
    (a : Disks.Arrow A C) : Prop :=
  let f := (M.e.hom ≫ a.u ≫ N.e.inv).hom
  let g := across M N k a
  let p := ModuleCat.ofHom (f.prodMap f)
  (∀ z x y, k.u (value D z x y) = value B z (k.u x) (k.u y)) ∧
  differential q M ≫ g = g ≫ differential q' N ∧
  sectionMap q M ≫ g = ModuleCat.ofHom k.u ≫ sectionMap q' N ∧
  formMap D M ≫ g = ModuleCat.ofHom k.w ≫ formMap B N ∧
  g ≫ fst B N = fst D M ≫ p ∧
  g ≫ retract q' N = retract q M ≫ p ∧
  (∀ x, f (iota q M x) = iota q' N (k.u x)) ∧
  ∀ w, retract q M (formMap D M w) = (0,M.e.inv (A.v (q.w.inc none w))) ∧
    retract q' N (formMap B N (k.w w)) = (0,N.e.inv (C.v (a.w (q.w.inc none w))))

/-- Independence from the choice of comparison into the injective
resolution. H records the images of local analytic primitives, l and
u the images of the two restricted Spencer generators. The premises
express only preservation of their differences and differentials.
The conclusion gives the homotopy on the punctured disk itself. -/
def Adjunction {K : Atlas} (m : Lift K M) : Prop :=
  ∀ (H : D.W →ₗ[ℂ] Pair K (M.R.I.X (-1)))
    (l : D.U →ₗ[ℂ] Sec (M.R.I.X (-1)) deleted)
    (u : D.W →ₗ[ℂ] Sec (M.R.I.X 0) deleted),
    (∀ w, (restrict _ K.ur (H w).2 - restrict _ K.ul (H w).1,
      restrict _ K.dl (H w).1 - restrict _ K.dr (H w).2) =
      ((augment M.R).hom.app (op K.up) (m.u.symm 0),
       (augment M.R).hom.app (op K.down) (m.v.symm (-(iota q M (variation D w)))))) →
    (∀ x, cutPair K _ (l x) =
      mapPair K (augment M.R) (m.l.symm (iota q M x),m.r.symm (iota q M x)) + H (D.a x)) →
    (∀ w, cutPair K _ (u w) = mapPair K (M.R.I.d (-1) 0) (H w)) →
    ∃ h : D.W →ₗ[ℂ] Sec (M.R.I.X (-1)) deleted,
      (∀ w, cutPair K _ (h w) = H w + m.σ (q.w.inc none w)) ∧
      (∀ x, l x = m.lower (q.n.inc none x) + h (D.a x)) ∧
      ∀ w, u w = m.upper (q.w.inc none w) + (M.R.I.d (-1) 0).hom.app (op deleted) (h w)

end BoundaryDR

/-- Analytic de Rham in the gluing presentation. On a nonintegral block
the acyclic point stalk gives c = id and variation = monodromy - id.
On the integral block the gluing is the period of the localized form. -/
def Normalized (F : RegularModules ⥤ Disks.Diagram) (M : ∀ A, Disks.Model A)
    {K : Atlas} (m : ∀ A, Lift K (M A)) : Prop :=
  ∃ (d : RegularModules → Diagram) (p : ∀ X, Frame (d X) X.obj)
    (q : ∀ X, Gluing (d X) (F.obj X)),
    (∀ X, Nonempty (Extension (p X)) ∧ Transport (q X) ∧ Reduced (d X) ∧ LocalExact (d X) ∧ Restricts (q X) (M (F.obj X)) ∧
      BoundaryDR.Adjunction (q X) (M (F.obj X)) (m _) ∧ BoundaryDR.Comparison (q X) (M (F.obj X)) (m _)) ∧
    ∀ {X Y : RegularModules} (f : X ⟶ Y), ∃ g, Matches (p X) (p Y) f.hom.hom g ∧
      Agrees (q X) (q Y) g (F.map f) ∧ AnalyticMap g ∧
      BoundaryDR.Natural (q X) (M _) (q Y) (M _) g (F.map f)
end GeoVolumeTwo.DOP04

namespace Specs.GeoVolumeTwo.DOP04
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.DOP04 RH CategoryTheory DerivedCategory

def horizontal : Prop := RhOpen.equivalence

def line : Prop :=
  Flow ∧ RhEuler.criterion ∧ RhStalk.analytic ∧ RhStalk.comparison ∧ RhStalk.spencer ∧ RhStalk.integer ∧ RhStalk.nonintegral ∧
  RhPeriod.horizontal ∧ RhPeriod.interval ∧ RhPeriod.restriction ∧ RhPeriod.derived ∧
  ∃ (F : RegularModules ⥤ Disks.Diagram) (G : Disks.Diagram ≌ PerverseCategory)
    (M : ∀ A, Disks.Model A)
    (e : ∀ A, Q.obj (Disks.total (M A)) ≅ (G.functor.obj A).obj),
    F.IsEquivalence ∧ (F ⋙ G.functor).IsEquivalence ∧
    ∃ (K : Atlas) (m : ∀ A, Lift K (M A)), Normalized F M m ∧ ∀ (A B : Disks.Diagram) (f : A ⟶ B),
      Induced (m A) (m B) f ((e A).hom ≫ (G.functor.map f).hom ≫ (e B).inv) ∧
      Disks.Compatible (M A) (M B) f
      ((e A).hom ≫ (G.functor.map f).hom ≫ (e B).inv)
end Specs.GeoVolumeTwo.DOP04
