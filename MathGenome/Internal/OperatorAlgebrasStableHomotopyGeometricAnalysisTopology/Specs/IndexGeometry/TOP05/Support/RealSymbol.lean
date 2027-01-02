import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A2
import Mathlib.Analysis.Quaternion

noncomputable section
namespace IndexGeometry.TOP05.RealSymbolSpec
open RealSpec RealGluingSpec BalancedSpec RealPencilSpec
open scoped Quaternion ComplexConjugate OnePoint
universe u

/-- Ordered monomial coordinates on the exterior algebra. Each bit records
whether the corresponding basis vector occurs. -/
abbrev Mask := Bool × Bool × Bool × Bool
abbrev Spinor := Mask → ℂ
def degree (p : Mask) := p.1.toNat + p.2.1.toNat + p.2.2.1.toNat + p.2.2.2.toNat
def κ (v : Spinor) : Spinor := fun p => conj (v p)
def parity (v : Spinor) : Spinor := fun p => (-1 : ℂ)^degree p * v p
def twist (v : Spinor) : Spinor := fun p => (-1 : ℂ)^(degree p * (degree p - 1) / 2) * v p
def sign (i : Bool) : ℂ := if i then -1 else 1

/-- Fourfold graded sum of two-by-two off-diagonal operators, in tensor
basis order. A factor to the right crosses the preceding parity operators. -/
abbrev Four := ℂ × ℂ × ℂ × ℂ
def gradedSum (l r : Four) (v : Spinor) : Spinor := fun (i,j,k,h) =>
  (if i then l.1 else r.1) * v (!i,j,k,h) + sign i * (
  (if j then l.2.1 else r.2.1) * v (i,!j,k,h) + sign j * (
  (if k then l.2.2.1 else r.2.2.1) * v (i,j,!k,h) + sign k *
  (if h then l.2.2.2 else r.2.2.2) * v (i,j,k,!h)))

def coords (x : ℍ) : Four := (x.re,x.imI,x.imJ,x.imK)
def z (x y : ℍ) := coords x + Complex.I • coords y
def create (x : ℍ) := gradedSum (coords x) 0
def contract (x : ℍ) := gradedSum 0 (coords x)
def a (x : ℍ) (v : Spinor) := create x v - contract x v
def bOp (y : ℍ) (v : Spinor) := Complex.I • (create y v + contract y v)
def D (x y : ℍ) (v : Spinor) := a x v + bOp y v
def lineProduct (w : Four) := gradedSum w (star w)
def pairing (v w : Spinor) := ∑ p, conj (v p) * w p

def algebraType : Prop :=
  (∀ x v w, pairing (create x v) w = pairing v (contract x w)) ∧
  (∀ v, twist (twist v) = v ∧ κ (twist v) = twist (κ v) ∧
    parity (twist v) = twist (parity v)) ∧
  ∀ x y v, D x y (D x y v) = -((‖x‖^2 + ‖y‖^2 : ℝ) : ℂ) • v ∧
    κ (D x y v) = D x (-y) (κ v) ∧ parity (D x y v) = -D x y (parity v) ∧
    twist (D x y (twist v)) = lineProduct (z x y) (parity v)

def rev : Map balancedSphere.action balancedSphere.action :=
  ⟨⟨_,balancedSphere.action.cont⟩,fun _ => rfl⟩
def signType : Prop :=
  (∀ w : Circle, H.get (↑(0 : ℂ) : S) (↑(w : ℂ) : S)
    (H.put ∞ (↑(w : ℂ) : S) (1 : ℂ)) = (w : ℂ)) ∧
  ofBundle _ (pull H rev) - ofBundle _ (one balancedSphere.action) = -b.val

abbrev A := {s : ℍ // ‖s‖ = 1}
def antipodal : Action A :=
  ⟨fun s => ⟨-s.val,by rw [norm_neg,s.property]⟩,
   continuous_subtype_val.neg.subtype_mk (fun s : A => (norm_neg s.val).trans s.property),fun s => Subtype.ext (neg_neg _)⟩
def plus : Pointed := added antipodal
def eight := sphere (fixed (ℍ × ℍ))
abbrev overA (Y : Pointed.{u}) := smashSpace Y plus
abbrev fourth (P : Pointed.{u}) := smash (smash (smash (smash P)))
def pt (P : Pointed.{u}) (Q : Pointed.{0}) (x : P.base) (y : Q.base) :
    (smashSpace P Q).base := Quot.mk _ (x,y)
def plane (P : Pointed.{u}) (x : P.base) (w : ℂ) : (smash P).base :=
  pt P balancedSphere x (w : S)
def fourPt (P : Pointed.{u}) (x : P.base) (w : Four) : (fourth P).base :=
  plane _ (plane _ (plane _ (plane P x w.1) w.2.1) w.2.2.1) w.2.2.2

/-- One reduced exterior product, detected on the Cartesian product. -/
def Step (P : Pointed.{u}) (c : KR0 balancedSphere.action)
    (e : reduced P ≃+ reduced (smash P)) : Prop :=
  ∃ (q : KR0 (smash P).action →+ KR0 (prod P.action))
    (m : KR0 P.action →+ KR0 balancedSphere.action →+ KR0 (prod P.action)),
    Pulls (collapseSphere P) q ∧
    (∀ E L, ∃ G, Tensor E L G ∧ m (ofBundle _ E) (ofBundle _ L) = ofBundle _ G) ∧
    Function.Injective (fun w : reduced (smash P) => q w.val) ∧
    ∀ w, q (e w).val = m w.val c

def Power (P : Pointed.{u}) (c : KR0 balancedSphere.action)
    (e : reduced P ≃+ reduced (fourth P)) : Prop :=
  ∃ e₁ e₂ e₃ e₄, Step P c e₁ ∧ Step (smash P) c e₂ ∧ Step (smash (smash P)) c e₃ ∧
    Step (smash (smash (smash P))) c e₄ ∧ e = ((e₁.trans e₂).trans e₃).trans e₄

def powerType : Prop :=
  ∀ P : Pointed.{u}, CompactSpace P.base → T2Space P.base →
    ∃ e, Power P b.val e ∧ Power P (-b.val) e

/-- The self-adjoint line operator and the relative product
D₁ ⊗ 1 + parity₁ ⊗ D₂ in the ordered tensor basis (paper L4759–4767). -/
def line (l : ℂ → ℂ) (w : ℂ) (v : Bool → ℂ) (i : Bool) :=
  (if i then l w else conj (l w)) * v (!i)

def box {T : Type} (d : (Bool → ℂ) → Bool → ℂ) (f : (T → ℂ) → T → ℂ)
    (v : Bool × T → ℂ) (p : Bool × T) :=
  d (fun i => v (i,p.2)) p.1 + sign p.1 * f (fun t => v (p.1,t)) p.2

def external (l : ℂ → ℂ) (w : Four) :=
  box (line l w.1) (box (line l w.2.1) (box (line l w.2.2.1) (line l w.2.2.2)))

/-- Inside-to-outside clutching is inverse to the chart convention for H.
The even block is compared in a single fixed Real parity-preserving frame. -/
def Represents (P : Pointed.{u}) (e : reduced P ≃+ reduced (fourth P)) : Prop :=
  ∃ l : C(ℂ,ℂ), (∀ w, l (conj w) = conj (l w)) ∧
    (∀ (w : Circle) (v : ℂ),
      (pull H rev).get ∞ (↑(w : ℂ) : S)
        ((pull H rev).put (↑(0 : ℂ) : S) (↑(w : ℂ) : S) v) = l w * v) ∧
    Power P (ofBundle _ (pull H rev) - ofBundle _ (one balancedSphere.action)) e ∧
    ∀ x y v, parity v = v → twist (D x y (twist v)) = external l (z x y) v

def transportType : Prop :=
  ∀ Y : Pointed.{u}, CompactSpace Y.base → T2Space Y.base →
    let P := overA Y
    ∃ (i : Arrow (smashSpace P eight) (fourth P))
      (e : reduced P ≃+ reduced (fourth P))
      (d : reduced P ≃+ reduced (smashSpace P eight)),
      Function.Bijective i.f ∧ Power P b.val e ∧ Represents P e ∧
      (∀ (u : Y.base) (s : A) (x y : ℍ),
        let t := pt Y plus u ((ins antipodal).f s)
        i.f (pt P eight t (↑(x,y) : OnePoint (ℍ × ℍ))) = fourPt P t (z x (s.val * y))) ∧
      Induces i (e.symm.trans d).toAddMonoidHom

abbrev Cube := ((S × S) × S) × S
abbrev cubeAction := prod (prod (prod balancedSphere.action))
abbrev smashFour := smash (smash (smash balancedSphere))
def nextCollapse {X : Type} [TopologicalSpace X] {t : Action X} (P : Pointed.{0})
    (g : Map t P.action) : Map (prod t) (smash P).action :=
  ⟨⟨fun p => pt P balancedSphere (g.f p.1) p.2,
    (collapseSphere P).f.continuous.comp (g.f.continuous.prodMap continuous_id)⟩,
    fun p => congrArg (fun x => pt P balancedSphere x (balancedSphere.action.act p.2))
      (g.eqv p.1)⟩
def crushFour : Map cubeAction smashFour.action :=
  nextCollapse (smash (smash balancedSphere)) (nextCollapse (smash balancedSphere)
    (collapseSphere balancedSphere))

def finitePt (w : Four) : Cube := (((↑w.1,↑w.2.1),↑w.2.2.1),↑w.2.2.2)
def center := finitePt 0
abbrev V := ((ℂ × ℂ) × ℂ × ℂ) × ((ℂ × ℂ) × ℂ × ℂ)
/-- Split by last bit, then by next-to-last bit, keeping the indicated total parity. -/
def readBlock (i : Bool) (v : Spinor) : V :=
  (((v (i,false,false,false),v (!i,true,false,false)),
    (v (!i,false,true,false),v (i,true,true,false))),
   ((v (!i,false,false,true),v (i,true,false,true)),
    (v (i,false,true,true),v (!i,true,true,true))))

def LocalFrame (E : RealBundle cubeAction) (e : V ≃ₗ[ℂ] E.F center) : Prop :=
  (∀ v, HEq (E.lift center (e v)) (e (star v))) ∧
  ∀ w, finitePt w ∈ E.U center

/-- A complex supported at zero on the product of compactifications.
Its difference class determines a unique reduced class on the smash
when the indicated pullback is injective. -/
def Clutched (c : reduced smashFour) : Prop :=
  ∃ (q : KR0 smashFour.action →+ KR0 cubeAction)
    (E F : RealBundle cubeAction) (m : Morph E F)
    (e : V ≃ₗ[ℂ] E.F center) (f : V ≃ₗ[ℂ] F.F center),
    Pulls crushFour q ∧ Function.Injective (fun u : reduced smashFour => q u.val) ∧
    q c.val = ofBundle _ E - ofBundle _ F ∧
    LocalFrame E e ∧ LocalFrame F f ∧
    (∀ p, p ≠ center → Function.Bijective (m.m p)) ∧
    ∀ x y v, ‖z x y‖ ≤ 1 → parity v = v →
      let p := finitePt (z x y)
      m.m p (E.put center p (e (readBlock false v))) =
        F.put center p (f (readBlock true (twist (D x y (twist v)))))

def descentType : Prop :=
  ∃ a₁ a₂ a₃, Step balancedSphere b.val a₁ ∧ Step (smash balancedSphere) b.val a₂ ∧
    Step (smash (smash balancedSphere)) b.val a₃ ∧ Clutched (a₃ (a₂ (a₁ b)))

end IndexGeometry.TOP05.RealSymbolSpec
