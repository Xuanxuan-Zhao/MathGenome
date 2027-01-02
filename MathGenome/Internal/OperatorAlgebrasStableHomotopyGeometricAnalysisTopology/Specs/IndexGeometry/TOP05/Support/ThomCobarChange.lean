import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorCoextension

noncomputable section
namespace IndexGeometry.TOP05.ThomCobarChangeSpec
open MilnorGradedModelSpec MilnorCoextensionSpec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p : ℕ} {I J K L : Type}
abbrev Space (p : ℕ) (I : Type) := Submodule (ZMod p) (Vec p I)
abbrev lin (f : I → Vec p J) := Finsupp.linearCombination (ZMod p) f
abbrev Word (p : ℕ) (I : Type) := List (B p) × I
abbrev Act (p : ℕ) (I : Type) := I → Tensor p (B p) I
def allBars (p : ℕ) : B p → Prop := fun _ => True
def delta (M : Model p) (q : B p → Prop) (i : B p) := project₂ q (M.comul i)
def Valid (M : Model p) (q : B p → Prop) (d : I → ℕ) (r : Act p I) : Prop :=
  (∀ i, (r i).filter (fun z => q z.1) = r i) ∧
  (∀ i, homogeneous (fun z => deg z.1 + d z.2) (d i) (r i)) ∧
  (∀ i, ext (fun z => M.eps z.1 • b p z.2) (r i) = b p i) ∧
  ∀ i, ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (delta M q z.1)) (r i) =
    ext (fun z => ten (b p z.1) (r z.2)) (r i)

def trivial (p : ℕ) (i : I) := b p (one p,i)
def regular (M : Model p) (z : B p × I) :=
  ext (fun w => b p (w.1,w.2,z.2)) (M.comul z.1)
def induced (M : Model p) (q : B p → Prop) (r : Act p I) : Space p (B p × I) :=
  LinearMap.ker (lin (fun z : B p × I =>
    ext (fun w => b p (w.1,w.2,z.2)) (rho M q (b p z.1)) - ten (b p z.1) (r z.2)))
def proj (M : Model p) (z : B p × I) := M.eps z.1 • b p z.2
def diag (M : Model p) (q : B p → Prop) (d : I → ℕ) (r : Act p I) (s : Act p J)
    (z : I × J) :=
  ext (fun a => ext (fun c => sign p (d a.2) (deg c.1) •
    ten (project q (M.mul a.1 c.1)) (b p (a.2,c.2))) (s z.2)) (r z.1)
def plus (d : I → ℕ) (e : J → ℕ) (z : I × J) := d z.1 + e z.2
def slice (i : I) (x : Tensor p I J) :=
  ext (fun z => if z.1 = i then b p z.2 else 0) x
def tensorSpace (I : Type) (S : Space p J) : Space p (I × J) :=
  ⨅ i : I, S.comap (lin (fun z : I × J => if z.1 = i then b p z.2 else 0))
def twist (M : Model p) (X : Comodule M.toCoalgebra I) (z : I × B p × J) :=
  ext (fun a => sign p (X.deg a.2) (deg z.2.1) •
    ten (M.mul a.1 z.2.1) (b p (a.2,z.2.2))) (X.coact z.1)
def forgetA (M : Model p) (z : I × B p × J) := M.eps z.2.1 • b p (z.1,z.2.2)

def prepend (a : B p) (x : Vec p (Word p I)) :=
  ext (fun z => b p (a::z.1,z.2)) x
/-- Unnormalized cofaces starting at position one, with alternating signs. -/
def tailD (M : Model p) (q : B p → Prop) (r : Act p I) (i : I) :
    List (B p) → Vec p (Word p I)
  | [] => ext (fun z => b p ([z.1],z.2)) (r i)
  | a::l => ext (fun z => b p (z.1::z.2::l,i)) (delta M q a) -
      prepend a (tailD M q r i l)
def cobar (M : Model p) (q : B p → Prop) (r : Act p I) :=
  lin (fun z : Word p I => b p (one p::z.1,z.2) - tailD M q r z.2 z.1)
def compareBars (q : B p → Prop) (f : I → Vec p J) :=
  lin (fun z : Word p I => if ∀ a ∈ z.1, q a then ten (b p z.1) (f z.2) else 0)
def chains (q : B p → Prop) (d : I → ℕ) (S : Space p I) (n t : ℕ) : Space p (Word p I) :=
  Submodule.span (ZMod p) {x | ∃ (l : List (B p)) (v : Vec p I) (k : ℕ),
    l.length = n ∧ (∀ a ∈ l, q a) ∧ (l.map deg).sum + k = t ∧
    v ∈ S ∧ homogeneous d k v ∧ x = ten (b p l) v}

structure ComplexData (p : ℕ) (I : Type) where
  C : ℕ → ℕ → Space p (Word p I)
  D : Module.End (ZMod p) (Vec p (Word p I))
def complex (M : Model p) (q : B p → Prop) (d : I → ℕ) (S : Space p I) (r : Act p I) :
    ComplexData p I := ⟨chains q d S,cobar M q r⟩
def IsComplex (X : ComplexData p I) : Prop :=
  ∀ n t x, x ∈ X.C n t → X.D x ∈ X.C (n+1) t ∧ X.D (X.D x) = 0
def cycles (X : ComplexData p I) (n t : ℕ) := X.C n t ⊓ LinearMap.ker X.D
def boundaries (X : ComplexData p I) (n t : ℕ) : Space p (Word p I) :=
  match n with
  | 0 => ⊥
  | m+1 => (X.C m t).map X.D
def classes (X : ComplexData p I) (n t : ℕ) :=
  (cycles X n t).map (boundaries X n t).mkQ
abbrev H (X : ComplexData p I) (n t : ℕ) := ↥(classes X n t)
def cls (X : ComplexData p I) (n t : ℕ) (x : cycles X n t) : H X n t :=
  ⟨(boundaries X n t).mkQ x.val, x.val,x.property,rfl⟩
def Quasi (X : ComplexData p I) (Y : ComplexData p J)
    (F : Vec p (Word p I) →ₗ[ZMod p] Vec p (Word p J)) : Prop :=
  IsComplex X ∧ IsComplex Y ∧
  (∀ n t x, x ∈ X.C n t → F x ∈ Y.C n t ∧ F (X.D x) = Y.D (F x)) ∧
  ∀ n t, ∃ e : H X n t ≃ₗ[ZMod p] H Y n t, ∀ x : cycles X n t,
    ∃ h : F x.val ∈ cycles Y n t, e (cls X n t x) =
      cls Y n t ⟨F x.val,h⟩

def push (M : Model p) (q : B p → Prop) (d : I → ℕ) (r : Act p I) :
    List (B p) → I → Vec p (Word p I)
  | [], i => b p ([],i)
  | a::l, i => ext (fun z => sign p (d z.2) (deg a) •
      ext (fun c => prepend c (push M q d r l z.2)) (project q (M.mul z.1 a))) (r i)
def cup (M : Model p) (q : B p → Prop) (d : I → ℕ) (r : Act p I)
    (m : I → I → Vec p I) (x y : Vec p (Word p I)) :=
  ext (fun a => ext (fun c => ext (fun z =>
    ten (b p (a.1 ++ z.1)) (m z.2 c.2)) (push M q d r c.1 a.2)) y) x
def Products (M : Model p) (q : B p → Prop) (d : I → ℕ) (r : Act p I)
    (S : Space p I) (e : J → ℕ) (s : Act p J) (f : I → Vec p J) : Prop :=
  ∀ (m : I → I → Vec p I) (u : J → J → Vec p J),
    (∀ x ∈ S, ∀ y ∈ S, ext f (ext (fun i => ext (m i) y) x) =
      ext (fun j => ext (u j) (ext f y)) (ext f x)) →
    ∀ n t k l x y, x ∈ chains (allBars p) d S n t → y ∈ chains (allBars p) d S k l →
    compareBars q f (cup M (allBars p) d r m x y) =
      cup M q e s u (compareBars q f x) (compareBars q f y)

def Result (M : Model p) (q : B p → Prop) (d : I → ℕ) (r : Act p I)
    (S : Space p I) (e : J → ℕ) (s : Act p J) (f : I → Vec p J) : Prop :=
  Quasi (complex M (allBars p) d S r) (complex M q e ⊤ s) (compareBars q f) ∧
    Products M q d r S e s f

def TensorLaw (M : Model p) (q : B p → Prop) (X : Comodule M.toCoalgebra I)
    (d : J → ℕ) (r : Act p J) : Prop :=
  let S := tensorSpace I (induced M q r)
  let e := plus X.deg d
  let s := diag M q X.deg X.coact r
  let a := plus X.deg (plus deg d)
  let R := diag M (allBars p) X.deg X.coact (regular M (I := J))
  Valid M q e s ∧
  (∃ iso : S ≃ₗ[ZMod p] induced M q s,
    (∀ x : S, (iso x).val = ext (twist M X) x.val) ∧
    (∀ n (x : S), homogeneous a n x.val ↔ homogeneous (plus deg e) n (iso x).val) ∧
    (∀ x : S, ext (regular M) (iso x).val =
        ext (fun z => ten (b p z.1) (twist M X z.2)) (ext R x.val)) ∧
    (∀ x : S, ext (proj M) (iso x).val = ext (forgetA M) x.val)) ∧
  Result M q a R S e s (forgetA M)

def change : Prop := ∀ (p : ℕ), Nat.Prime p → ∀ M : Model p, GeneratorLaws M →
  (∀ (q : B p → Prop), q = E ∨ q = E0 →
    (∀ (J : Type) (d : J → ℕ) (r : Act p J), Valid M q d r →
      Result M q (plus deg d) (regular M) (induced M q r) d r (proj M) ∧
      ∀ (I : Type) (X : Comodule M.toCoalgebra I), TensorLaw M q X d r) ∧
    (∀ (J : Type) (d : J → ℕ), Valid M q d (trivial p) ∧
      ∀ x : Tensor p (B p) J, x ∈ induced M q (trivial p) ↔
        ∀ j : J, fixed M q (ext (fun z => if z.2 = j then b p z.1 else 0) x)) ∧
    (∀ (I J K L : Type) (f : I → Vec p J) (g : K → Vec p L)
      (a : I → Vec p K) (c : J → Vec p L), (∀ i, ext g (a i) = ext c (f i)) →
      ∀ x, compareBars q g (compareBars (allBars p) a x) =
        compareBars q c (compareBars q f x))) ∧
  ∀ (J : Type) (x : Tensor p (B p) J), x ∈ induced M E (trivial p) ↔
    x.filter (fun z => P z.1) = x
end IndexGeometry.TOP05.ThomCobarChangeSpec
