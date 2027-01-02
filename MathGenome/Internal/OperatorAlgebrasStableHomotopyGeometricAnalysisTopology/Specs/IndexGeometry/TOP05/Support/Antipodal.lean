import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A3

noncomputable section
namespace IndexGeometry.TOP05.AntipodalSpec
open RealSpec RealGluingSpec BalancedSpec JointGeometry.Spectra.Specs
universe u

variable {P Q R : Pointed.{u}}
abbrev Good (P : Pointed.{u}) := CompactSpace P.base ∧ T2Space P.base

def pt (P : Pointed.{u}) (T : Pointed.{0}) (x : P.base) (z : T.base) :
    (smashSpace P T).base := Quot.mk _ (x,z)

def extend (T : Pointed.{0}) (i : Arrow P Q) :
    Arrow (smashSpace P T) (smashSpace Q T) := by
  let f : P.base × T.base → Q.base × T.base := Prod.map i.f id
  let w (X : Pointed.{u}) (p : X.base × T.base) := p.1 = X.base.point ∨ p.2 = T.base.point
  have hw : ∀ p, w P p → w Q (f p) :=
    fun _ h => h.imp (fun e => (congrArg i.f e).trans i.pt) id
  have h : ∀ a b, collapseRel (w P) a b → collapseRel (w Q) (f a) (f b) :=
    fun a b e => ⟨hw a e.1,hw b e.2⟩
  refine ⟨⟨⟨Quot.map f h,continuous_quot_map h (i.f.continuous.prodMap continuous_id)⟩,?_⟩,?_⟩
  · rintro ⟨x,z⟩
    exact congrArg (fun y => pt Q T y (T.action.act z)) (i.eqv x)
  · exact Quot.sound (r := collapseRel (w Q)) (a := (i.f P.base.point,T.base.point))
      (b := (Q.base.point,T.base.point)) ⟨Or.inr rfl,Or.inr rfl⟩

abbrev rep (T : Pointed.{0}) (n : ℕ) (P : Pointed.{u}) :=
  (fun X => smashSpace X T)^[n] P

def lifts (T : Pointed.{0}) : (n : ℕ) → {X Y : Pointed.{u}} → Arrow X Y →
    Arrow (rep T n X) (rep T n Y)
  | 0, _, _, i => i
  | n+1, _, _, i => lifts T n (extend T i)

abbrev shift (q : ℤ) (i : Arrow P Q) : Arrow (suspended q P) (suspended q Q) :=
  lifts (sphere (if q ≤ 0 then fixedLine else reversedLine)) q.natAbs i

def Cofib (i : Arrow P Q) (p : Arrow Q R) : Prop :=
  Function.Injective i.f ∧ Function.Surjective p.f ∧
  (∀ y, p.f y = R.base.point ↔ y ∈ Set.range i.f) ∧
  ∀ y z, p.f y = p.f z → y = z ∨ p.f y = R.base.point

abbrev Transport (q : ℤ) := ∀ X : Pointed.{u}, Good X →
  graded q X ≃+ reduced (susp (suspended (q+1) X))

def ExactTransport (q : ℤ) (e : Transport.{u} q) : Prop :=
  (∀ {X Y : Pointed.{u}} (hx : Good X) (hy : Good Y) (i : Arrow X Y),
    ∃ r s, Induces (shift q i) r ∧ Induces (extend (sphere fixedLine) (shift (q+1) i)) s ∧
      ∀ z, e X hx (r z) = s (e Y hy z)) ∧
  ∀ {X Y Z : Pointed.{u}} (hx : Good X) (_hy : Good Y) (_hz : Good Z)
    (i : Arrow X Y) (p : Arrow Y Z), Cofib i p →
    ∃ a f r c d, Induces (shift q i) a ∧ Induces (shift (q+1) p) f ∧
      Induces (shift (q+1) i) r ∧ Boundary (shift (q+1) i) (shift (q+1) p) c d ∧
      Function.Exact a (d.comp (e X hx).toAddMonoidHom) ∧
      Function.Exact (d.comp (e X hx).toAddMonoidHom) f ∧ Function.Exact f r

def transportType : Prop := ∀ q, ∃ e : Transport.{u} q, ExactTransport q e

abbrev V := EuclideanSpace ℝ (Fin 4)
def sign : Action V := ⟨Neg.neg,continuous_neg,neg_neg⟩
def rim : Locus sign :=
  ⟨Metric.sphere 0 1, Metric.isClosed_sphere, by
    intro x h
    change -x ∈ Metric.sphere (0 : V) 1
    simpa only [Metric.mem_sphere,dist_zero_right,norm_neg] using h⟩
abbrev A := added (subAction rim)
abbrev B := sphere sign

def origin (X : Pointed.{u}) : Arrow X (smashSpace X B) where
  f := ⟨fun x => pt X B x (↑(0 : V) : OnePoint V),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩
  eqv x := congrArg (fun v : V => pt X B (X.action.act x) (↑v : OnePoint V)) neg_zero.symm
  pt := Quot.sound (r := collapseRel (fun p : X.base × B.base =>
    p.1 = X.base.point ∨ p.2 = B.base.point))
    (a := (X.base.point,(↑(0 : V) : OnePoint V))) (b := (X.base.point,B.base.point))
    ⟨Or.inl rfl,Or.inl rfl⟩

abbrev Delta (q : ℤ) := ∀ X : Pointed.{u}, Good X →
  graded q (smashSpace X A) →+ graded (q+1) (smashSpace X B)

def shortType : Prop := ∀ q, ∃ d : Delta.{u} q,
  (∀ (X : Pointed.{u}) (hx : Good X),
    ∃ (p : Arrow (smashSpace X A) X) (r : _),
      (∀ x a, p.f (pt X A x ((ins _).f a)) = x) ∧ Induces (shift q p) r ∧
      Function.Injective r ∧ Function.Exact r (d X hx) ∧ Function.Surjective (d X hx)) ∧
  ∀ {X Y : Pointed.{u}} (hx : Good X) (hy : Good Y) (i : Arrow X Y),
    ∃ r s, Induces (shift q (extend A i)) r ∧ Induces (shift (q+1) (extend B i)) s ∧
      ∀ z, d X hx (r z) = s (d Y hy z)

open JointTopology.Bundles.Clutch ClassicalGroups in
def torsionType : Prop := ∀ b : Rim 4, ∀ x : red ℝ b, x + x = 0 → x = 0

abbrev F := sphere fixedLine
def Mobius (η : reduced F) : Prop :=
  ∃ (i : Arrow F balancedSphere) (r : _), (∀ x : ℝ, i.f (↑x : OnePoint ℝ) = (↑(x : ℂ) : S)) ∧
    Induces i r ∧ r b = η

def mobiusType : Prop := ∃ η, Mobius η ∧ η + η = 0

def BottStep (X : Pointed.{u}) (e : reduced X ≃+ reduced (smash X)) : Prop :=
  ∃ (q : KR0 (smash X).action →+ KR0 (RealPencilSpec.prod X.action))
    (m : KR0 X.action →+ KR0 balancedSphere.action →+ KR0 (RealPencilSpec.prod X.action)),
    Pulls (collapseSphere X) q ∧
    (∀ E L, ∃ D, Tensor E L D ∧ m (ofBundle _ E) (ofBundle _ L) = ofBundle _ D) ∧
    Function.Injective (fun z : reduced (smash X) => q z.val) ∧
    ∀ z, q (e z).val = m z.val b.val

abbrev four (X : Pointed.{u}) := smash (smash (smash (smash X)))
def tuple (X : Pointed.{u}) (x : X.base) (z : Fin 4 → ℂ) : (four X).base :=
  pt _ balancedSphere (pt _ balancedSphere (pt _ balancedSphere
    (pt X balancedSphere x (↑(z 0) : S)) (↑(z 1) : S)) (↑(z 2) : S)) (↑(z 3) : S)

def fixedTuple (X : Pointed.{u}) (x : X.base) (t : V) : (neg 4 X).base :=
  smashPt _ (smashPt _ (smashPt _ (smashPt X x (↑(t 0) : OnePoint ℝ))
    (↑(t 1) : OnePoint ℝ)) (↑(t 2) : OnePoint ℝ)) (↑(t 3) : OnePoint ℝ)

/-- Restricting each balanced factor to the fixed line is exterior multiplication
by the Möbius class. The coordinate permutation places the four imaginary
coordinates in the sign representation. -/
def fourthType : Prop := ∀ X : Pointed.{u}, Good X →
  ∃ (a : reduced X ≃+ reduced (smash X))
    (b₁ : reduced (smash X) ≃+ reduced (smash (smash X)))
    (c : reduced (smash (smash X)) ≃+ reduced (smash (smash (smash X))))
    (d : reduced (smash (smash (smash X))) ≃+ reduced (four X))
    (k : Arrow (neg 4 (smashSpace X B)) (four X)) (l : Arrow (neg 4 X) (four X))
    (r : reduced (four X) ≃+ reduced (neg 4 (smashSpace X B))) (s : _) (j : _),
    BottStep X a ∧ BottStep _ b₁ ∧ BottStep _ c ∧ BottStep _ d ∧
    (∀ x (v t : V), k.f (fixedTuple _ (pt X B x (↑v : OnePoint V)) t) =
      tuple X x (fun i => t i + (v i : ℂ) * Complex.I)) ∧
    (∀ x t, l.f (fixedTuple X x t) = tuple X x (fun i => t i)) ∧
    Induces k r.toAddMonoidHom ∧ Induces l s ∧ Induces (lifts F 4 (origin X)) j ∧
    ∀ z, j (r (d (c (b₁ (a z))))) = s (d (c (b₁ (a z)))) ∧ s (d (c (b₁ (a z)))) = 0

def zeroType : Prop := ∀ (q : ℤ) (X : Pointed.{u}), Good X →
  Induces (shift q (origin X)) 0

end IndexGeometry.TOP05.AntipodalSpec
