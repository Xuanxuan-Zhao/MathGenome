import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.CupProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DeckChains
import Mathlib.LinearAlgebra.TensorProduct.Basic
noncomputable section
namespace IndexGeometry.TOP08.LocalSpec
open P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open scoped TensorProduct
universe u v w

structure System (X : Type u) [TopologicalSpace X] where
  F : X → Type v
  ab : ∀ x, AddCommGroup (F x)
  transport : ∀ {x y : X}, PathClass x y → F x ≃+ F y
  refl : ∀ x a, transport (Path.Homotopic.Quotient.refl x) a = a
  comp : ∀ {x y z : X} (p : PathClass x y) (q : PathClass y z) a,
    transport (p.trans q) a = transport q (transport p a)

attribute [instance] System.ab

variable {X : Type u} [TopologicalSpace X] (b : X)
def appendPath {x y : X} (p : PathClass x y) : PathClass b x ≃ PathClass b y where
  toFun q := q.trans p
  invFun q := q.trans p.symm
  left_inv q := by simp [Path.Homotopic.Quotient.trans_assoc]
  right_inv q := by simp [Path.Homotopic.Quotient.trans_assoc]

abbrev regular : System.{u,u} X where
  F x := PathClass b x →₀ ℤ
  ab _ := inferInstance
  transport p := Finsupp.domCongr (appendPath b p)
  refl x a := by
    change Finsupp.domCongr _ a = a
    ext q
    change a (q.trans (Path.Homotopic.Quotient.refl x).symm) = a q
    congr 1
    apply (appendPath b (Path.Homotopic.Quotient.refl x)).injective
    exact ((appendPath b (Path.Homotopic.Quotient.refl x)).apply_symm_apply q).trans (Path.Homotopic.Quotient.trans_refl q).symm
  comp p q a := by
    ext r
    change a (r.trans (p.trans q).symm) = a ((r.trans q.symm).trans p.symm)
    congr 1
    apply (appendPath b (p.trans q)).injective
    change (r.trans (p.trans q).symm).trans (p.trans q) = ((r.trans q.symm).trans p.symm).trans (p.trans q)
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc _ p q]
    simp [Path.Homotopic.Quotient.trans_assoc]

def pull {Y : Type w} [TopologicalSpace Y] (f : C(Y,X)) (L : System.{u,v} X) :
    System.{w,v} Y where
  F y := L.F (f y)
  ab _ := inferInstance
  transport p := L.transport (p.map f)
  refl y a := by
    rw [show (Path.Homotopic.Quotient.refl y).map f = Path.Homotopic.Quotient.refl (f y)
      from (FundamentalGroupoid.map f).map_id ⟨y⟩]
    exact L.refl _ _
  comp p q a := by
    rw [show (p.trans q).map f = (p.map f).trans (q.map f) from
      (FundamentalGroupoid.map f).map_comp (X := ⟨_⟩) (Y := ⟨_⟩) (Z := ⟨_⟩) p q]
    exact L.comp _ _ _

abbrev unitG (g : Pi1 X b) : groupRing b := MonoidAlgebra.single g 1

variable (L : System.{u,v} X) (C : Type w) [AddCommGroup C] [Module (groupRing b) C]

def relations : Submodule ℤ (L.F b ⊗[ℤ] C) :=
  Submodule.span ℤ {z | ∃ (g : Pi1 X b) (a : L.F b) (c : C),
    z = L.transport (pathClass g) a ⊗ₜ[ℤ] c - a ⊗ₜ[ℤ] (unitG b g • c)}

abbrev Balanced := (L.F b ⊗[ℤ] C) ⧸ relations b L C

def equivariant : AddSubgroup (C →+ L.F b) where
  carrier := {f | ∀ g c, L.transport (pathClass g) (f (unitG b g • c)) = f c}
  zero_mem' := by intro g c; simp
  add_mem' := by
    intro f h hf hh g c
    simp only [AddMonoidHom.add_apply, map_add, hf g c, hh g c]
  neg_mem' := by
    intro f hf g c
    simp only [AddMonoidHom.neg_apply, map_neg, hf g c]

def loopCoords : (regular b).F b ≃+ groupRing b :=
  (Finsupp.domCongr (show PathClass b b ≃ Pi1 X b from
    ⟨ofClass,pathClass,fun _ => rfl,fun _ => rfl⟩)).trans MonoidAlgebra.coeffAddEquiv.symm

def regularAction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (g : Pi1 X b) (a : (regular b).F b),
    loopCoords b ((regular b).transport (pathClass g) a) = loopCoords b a * unitG b g

def regularTensor : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    (C : Type w) [AddCommGroup C] [Module (groupRing b) C],
    ∃ e : Balanced b (regular b) C ≃ₗ[ℤ] C,
      ∀ a c, e ((relations b (regular b) C).mkQ (a ⊗ₜ[ℤ] c)) = loopCoords b a • c

abbrev pureTensor (a : L.F b) (c : C) : Balanced b L C :=
  (relations b L C).mkQ (a ⊗ₜ[ℤ] c)

def tensorMap : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (L : System.{u,v} X)
    {C D : Type w} [AddCommGroup C] [AddCommGroup D]
    [Module (groupRing b) C] [Module (groupRing b) D] (d : C →ₗ[groupRing b] D),
    ∃! f : Balanced b L C →ₗ[ℤ] Balanced b L D,
      ∀ a c, f (pureTensor b L C a c) = pureTensor b L D a (d c)

def regularNatural : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {C D : Type w} [AddCommGroup C] [AddCommGroup D]
    [Module (groupRing b) C] [Module (groupRing b) D] (d : C →ₗ[groupRing b] D)
    (f : Balanced b (regular b) C →ₗ[ℤ] Balanced b (regular b) D)
    (i : Balanced b (regular b) C ≃ₗ[ℤ] C) (j : Balanced b (regular b) D ≃ₗ[ℤ] D),
    (∀ a c, f (pureTensor b (regular b) C a c) = pureTensor b (regular b) D a (d c)) →
    (∀ a c, i (pureTensor b (regular b) C a c) = loopCoords b a • c) →
    (∀ a c, j (pureTensor b (regular b) D a c) = loopCoords b a • c) →
    ∀ z, j (f z) = d (i z)

/-- The inverse converts forward transport to a left module for deck cochains. -/
def monodromy : Pi1 X b →* Module.End ℤ (L.F b) where
  toFun g := (L.transport (pathClass g⁻¹)).toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext a
    change L.transport (pathClass (1 : Pi1 X b)⁻¹) a = a
    rw [inv_one]
    exact L.refl _ _
  map_mul' g h := by
    ext a
    change L.transport (pathClass (g*h)⁻¹) a =
      L.transport (pathClass g⁻¹) (L.transport (pathClass h⁻¹) a)
    rw [mul_inv_rev]
    exact L.comp (pathClass h⁻¹) (pathClass g⁻¹) a

def action := MonoidAlgebra.lift ℤ (Module.End ℤ (L.F b)) (Pi1 X b) (monodromy b L)

@[instance_reducible] def fibreModule : Module (groupRing b) (L.F b) :=
  Module.compHom (L.F b) (action b L).toRingHom

def cochainHom : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (L : System.{u,v} X)
    (C : Type w) [AddCommGroup C] [Module (groupRing b) C],
    letI := fibreModule b L
    ∃ e : (equivariant b L C) ≃+ (C →ₗ[groupRing b] L.F b), ∀ f c, e f c = f.val c

open DeckSpec P202.Cellular SubgroupCover
open JointTopology.CellComparison JointTopology.CellQuotients JointTopology.CellChains
open P202Specs.CellularChains

abbrev FreeDeck {X : Type u} [TopologicalSpace X] [CWStructure X] {Y : Type v}
    [TopologicalSpace Y] (b : Y) (A : Subcomplex X) (n : ℕ) :=
  RelCell A n →₀ groupRing b

def regularRelative : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
    {Y : Type v} [TopologicalSpace Y] (f : C(X,Y)) (b : Y),
    Covering (endpoint (⊥ : Subgroup (Pi1 Y b))) →
    ∀ A : Subcomplex X,
    ∃ (_ : CWStructure (Space f b)) (B : Subcomplex (Space f b))
      (a : Action (Pi1 Y b) B)
      (r : ∀ n, group B ℤ ℤ n ≃+ FreeDeck b A n)
      (δ : ∀ n, FreeDeck b A (n+1) →ₗ[groupRing b] FreeDeck b A n)
      (D : ∀ n, Balanced b (regular b) (FreeDeck b A (n+1)) →ₗ[ℤ]
        Balanced b (regular b) (FreeDeck b A n))
      (e : ∀ n, Balanced b (regular b) (FreeDeck b A n) ≃+ group B ℤ ℤ n),
      B.carrier = projection f b ⁻¹' A.carrier ∧
      (∀ g x, (a.act g).map x = move g x) ∧ Nonempty (Comparison a) ∧
      (∀ n g x, r n (leftC a g n x) = unitG b g • r n x) ∧
      (∀ n x, δ n (r (n+1) x) = r n (boundary B ℤ ℤ n x)) ∧
      (∀ n t c, D n (pureTensor b (regular b) _ t c) =
        pureTensor b (regular b) _ t (δ n c)) ∧
      (∀ n t c, r n (e n (pureTensor b (regular b) _ t c)) = loopCoords b t • c) ∧
      (∀ n z, e n (D n z) = boundary B ℤ ℤ n (e (n+1) z)) ∧
      ∀ n z, D n (D (n+1) z) = 0

open scoped DirectSum
open scoped Classical

/-- Fibres at chosen points of the cells or simplices, with one reference path
for each lift. The translated lift is labelled by the prepended loop. -/
abbrev FibreChains {I : Type w} (x : I → X) := ⨁ i, L.F (x i)

abbrev insertCoeff {I : Type w} (x : I → X) (i : I) :=
  DirectSum.lof ℤ I (fun j => L.F (x j)) i

def chainFibres : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (L : System.{u,v} X)
    {I : Type w} (x : I → X) (p : ∀ i, PathClass b (x i)),
    ∃ e : Balanced b L (I →₀ groupRing b) ≃ₗ[ℤ] FibreChains L x,
      ∀ (i : I) (g : Pi1 X b) (a : L.F b),
        e (pureTensor b L _ a (Finsupp.single i (unitG b g))) =
          insertCoeff L x i (L.transport ((pathClass g).trans (p i)) a)

def cochainFibres : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (L : System.{u,v} X)
    {I : Type w} (x : I → X) (p : ∀ i, PathClass b (x i)),
    ∃ e : (equivariant b L (I →₀ groupRing b)) ≃+ (∀ i, L.F (x i)),
      ∀ f i g, L.transport ((pathClass g).trans (p i))
        (f.val (Finsupp.single i (unitG b g))) = e f i

universe t
section
variable {Z : Type w} [TopologicalSpace Z] [CWStructure Z] (f : C(Z,X))
    (A : Subcomplex Z)

abbrev centre (n : ℕ) : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩

abbrev site (n : ℕ) (i : RelCell A n) := f (characteristic Z n i.val (centre n))

abbrev CellChain (n : ℕ) := FibreChains L (site f A n)
abbrev CellCo (n : ℕ) := ∀ i, L.F (site f A n i)

def cellularComparison : Prop :=
  ∀ {Z : Type w} [TopologicalSpace Z] [CWStructure Z]
    {X : Type u} [TopologicalSpace X] (f : C(Z,X)) (b : X),
    Covering (endpoint (⊥ : Subgroup (Pi1 X b))) →
    ∀ (A : Subcomplex Z) (L : System.{u,v} X)
      (l : ∀ n (i : RelCell A n), Lift f b i.val) (ε : ∀ n, RelCell A n → ℤˣ),
    ∃ (_ : CWStructure (Space f b)) (B : Subcomplex (Space f b))
      (a : Action (Pi1 X b) B)
      (i : ∀ n, RelLift f b A n ≃ Index B n)
      (d : ∀ n, Module.Basis (Index B n) ℤ (group B ℤ ℤ n))
      (r : ∀ n, group B ℤ ℤ n ≃+ FreeDeck b A n)
      (δ : ∀ n, FreeDeck b A (n+1) →ₗ[groupRing b] FreeDeck b A n)
      (p : ∀ n c, PathClass b (site f A n c))
      (e : ∀ n, Balanced b L (FreeDeck b A n) ≃ₗ[ℤ] CellChain L f A n)
      (j : ∀ n, equivariant b L (FreeDeck b A n) ≃+ CellCo L f A n)
      (D : ∀ n, CellChain L f A (n+1) →ₗ[ℤ] CellChain L f A n)
      (E : ∀ n, CellCo L f A n →+ CellCo L f A (n+1)),
      B.carrier = projection f b ⁻¹' A.carrier ∧
      (∀ g x, (a.act g).map x = move g x) ∧ Nonempty (Comparison a) ∧
      (∀ n k, characteristic (Space f b) n (i n k).val = k.2.val) ∧
      (∀ n, oriented B n (d n)) ∧
      (∀ n c, r n ((ε n c : ℤ) • d n (i n ⟨c,l n c⟩)) = Finsupp.single c 1) ∧
      (∀ n g x, r n (leftC a g n x) = unitG b g • r n x) ∧
      (∀ n x, δ n (r (n+1) x) = r n (boundary B ℤ ℤ n x)) ∧
      (∀ n c, mkClass ⊥ (p n c) = ((l n c).val (centre n)).val.2) ∧
      (∀ n c g t, e n (pureTensor b L _ t (Finsupp.single c (unitG b g))) =
        insertCoeff L (site f A n) c (L.transport ((pathClass g).trans (p n c)) t)) ∧
      (∀ n (h : equivariant b L (FreeDeck b A n)) c g, L.transport ((pathClass g).trans (p n c))
        (h.val (Finsupp.single c (unitG b g))) = j n h c) ∧
      (∀ n t z, D n (e (n+1) (pureTensor b L _ t z)) =
        e n (pureTensor b L _ t (δ n z))) ∧
      (∀ n h z, ((j (n+1)).symm (E n (j n h))).val z = h.val (δ n z)) ∧
      (∀ n z, D n (D (n+1) z) = 0) ∧
      ∀ n h, E (n+1) (E n h) = 0
end

universe s r
/-- Pair the front cochain with the chain coefficient before retaining the back face. -/
structure Pairing (A : System.{u,v} X) (B : System.{u,s} X) (K : System.{u,r} X) where
  pair : ∀ x, A.F x →ₗ[ℤ] B.F x →ₗ[ℤ] K.F x
  natural : ∀ {x y : X} (p : PathClass x y) a c,
    K.transport p (pair x a c) = pair y (A.transport p a) (B.transport p c)

section
variable {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
  {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]

def deckMove (U : Type w) [AddCommGroup U] [Module (groupRing b) U] (g : Pi1 X b) :
    U →ₗ[ℤ] U :=
  (DistribSMul.toAddMonoidHom U (unitG b g)).toIntLinearMap

def DiagonalEquivariant (Δ : U →ₗ[ℤ] V ⊗[ℤ] W) : Prop :=
  ∀ g c, Δ (unitG b g • c) = TensorProduct.map (deckMove b V g) (deckMove b W g) (Δ c)

def frontValue (m : Pairing A B K) (h : equivariant b A V) (a : B.F b) :
    V ⊗[ℤ] W →ₗ[ℤ] Balanced b K W :=
  (relations b K W).mkQ.comp (TensorProduct.map
    (((m.pair b).flip a).comp h.val.toIntLinearMap) LinearMap.id)

def IsFrontCap (m : Pairing A B K) (Δ : U →ₗ[ℤ] V ⊗[ℤ] W) (h : equivariant b A V)
    (F : Balanced b B U →ₗ[ℤ] Balanced b K W) : Prop :=
  ∀ a c, F (pureTensor b B U a c) = frontValue b m h a (Δ c)
end

def capDescent : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
    {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]
    (m : Pairing A B K) (Δ : U →ₗ[ℤ] V ⊗[ℤ] W), DiagonalEquivariant b Δ →
    ∃! cap : equivariant b A V →ₗ[ℤ] Balanced b B U →ₗ[ℤ] Balanced b K W,
      ∀ h, IsFrontCap b m Δ h (cap h)

abbrev integral (f : Type w) [AddCommGroup f] (g : Type w) [AddCommGroup g]
    {X : Type u} [TopologicalSpace X] (b : X)
    [Module (groupRing b) f] [Module (groupRing b) g] (l : f →ₗ[groupRing b] g) :=
  l.toAddMonoidHom.toIntLinearMap

def capNaturality : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
    {U V W U' V' W' : Type w}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]
    [Module (groupRing b) U'] [Module (groupRing b) V'] [Module (groupRing b) W']
    (m : Pairing A B K)
    (Δ : U →ₗ[ℤ] V ⊗[ℤ] W) (Δ' : U' →ₗ[ℤ] V' ⊗[ℤ] W')
    (f : U →ₗ[groupRing b] U') (g : V →ₗ[groupRing b] V') (k : W →ₗ[groupRing b] W')
    (F : Balanced b B U →ₗ[ℤ] Balanced b B U') (G : Balanced b K W →ₗ[ℤ] Balanced b K W')
    (h : equivariant b A V) (h' : equivariant b A V')
    (c : Balanced b B U →ₗ[ℤ] Balanced b K W) (c' : Balanced b B U' →ₗ[ℤ] Balanced b K W'),
    (∀ x, Δ' (f x) = TensorProduct.map (integral _ _ b g) (integral _ _ b k) (Δ x)) →
    (∀ a z, F (pureTensor b B U a z) = pureTensor b B U' a (f z)) →
    (∀ a z, G (pureTensor b K W a z) = pureTensor b K W' a (k z)) →
    (∀ x, h.val x = h'.val (g x)) →
    IsFrontCap b m Δ h c → IsFrontCap b m Δ' h' c' →
    ∀ z, c' (F z) = G (c z)

def capBoundary : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
    {U V W U' V' W' : Type w}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]
    [Module (groupRing b) U'] [Module (groupRing b) V'] [Module (groupRing b) W']
    (m : Pairing A B K) (p : ℕ)
    (Δ : U →ₗ[ℤ] V ⊗[ℤ] W) (l : U' →ₗ[ℤ] V' ⊗[ℤ] W) (r : U' →ₗ[ℤ] V ⊗[ℤ] W')
    (d : U' →ₗ[groupRing b] U) (g : V' →ₗ[groupRing b] V) (k : W' →ₗ[groupRing b] W)
    (D : Balanced b B U' →ₗ[ℤ] Balanced b B U) (E : Balanced b K W' →ₗ[ℤ] Balanced b K W)
    (h : equivariant b A V) (dh : equivariant b A V')
    (c : Balanced b B U →ₗ[ℤ] Balanced b K W) (cl : Balanced b B U' →ₗ[ℤ] Balanced b K W)
    (cr : Balanced b B U' →ₗ[ℤ] Balanced b K W'),
    (∀ x, Δ (d x) = TensorProduct.map (integral _ _ b g) LinearMap.id (l x) +
      (-1 : ℤ)^p • TensorProduct.map LinearMap.id (integral _ _ b k) (r x)) →
    (∀ a z, D (pureTensor b B U' a z) = pureTensor b B U a (d z)) →
    (∀ a z, E (pureTensor b K W' a z) = pureTensor b K W a (k z)) →
    (∀ x, dh.val x = h.val (g x)) →
    IsFrontCap b m Δ h c → IsFrontCap b m l dh cl → IsFrontCap b m r h cr →
    ∀ z, c (D z) = cl z + (-1 : ℤ)^p • E (cr z)


section
variable {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
  {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]

def cupValue (m : Pairing A B K) (h : equivariant b A V) (k : equivariant b B W) :
    V ⊗[ℤ] W →ₗ[ℤ] K.F b :=
  (TensorProduct.lift (m.pair b)).comp
    (TensorProduct.map h.val.toIntLinearMap k.val.toIntLinearMap)

def Invariant (q : A.F b →ₗ[ℤ] B.F b →ₗ[ℤ] ℤ) : Prop :=
  ∀ g a c, q (A.transport (pathClass g) a) (B.transport (pathClass g) c) = q a c

def Evaluates (q : A.F b →ₗ[ℤ] B.F b →ₗ[ℤ] ℤ) (h : equivariant b A U)
    (E : Balanced b B U →ₗ[ℤ] ℤ) : Prop :=
  ∀ a x, E (pureTensor b B U a x) = q (h.val x) a
end

def evaluation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X}
    {U : Type w} [AddCommGroup U] [Module (groupRing b) U]
    (q : A.F b →ₗ[ℤ] B.F b →ₗ[ℤ] ℤ) (h : equivariant b A U),
    Invariant b (A := A) (B := B) q →
    ∃! E : Balanced b B U →ₗ[ℤ] ℤ, Evaluates b q h E

def cupDescent : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
    {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]
    (m : Pairing A B K) (Δ : U →ₗ[ℤ] V ⊗[ℤ] W), DiagonalEquivariant b Δ →
    ∀ (h : equivariant b A V) (k : equivariant b B W),
    ∃! t : equivariant b K U, ∀ x, t.val x = cupValue b m h k (Δ x)

def capEvaluation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A B C D E : System.{u,v} X}
    {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]
    (ac : Pairing A C E) (ab : Pairing A B D)
    (be : B.F b →ₗ[ℤ] E.F b →ₗ[ℤ] ℤ) (dc : D.F b →ₗ[ℤ] C.F b →ₗ[ℤ] ℤ)
    (Δ : U →ₗ[ℤ] V ⊗[ℤ] W) (h : equivariant b A V) (k : equivariant b B W)
    (cup : equivariant b D U) (cap : Balanced b C U →ₗ[ℤ] Balanced b E W)
    (l : Balanced b E W →ₗ[ℤ] ℤ) (r : Balanced b C U →ₗ[ℤ] ℤ),
    (∀ a t c, be t (ac.pair b a c) = dc (ab.pair b a t) c) →
    (∀ x, cup.val x = cupValue b ab h k (Δ x)) →
    IsFrontCap b ac Δ h cap → Evaluates b be k l → Evaluates b dc cup r →
    ∀ z, l (cap z) = r z


def capProduct : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A B C D E F : System.{u,v} X}
    {U V W T P Q : Type w}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup T] [AddCommGroup P] [AddCommGroup Q]
    [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]
    [Module (groupRing b) T] [Module (groupRing b) P] [Module (groupRing b) Q]
    (ac : Pairing A C E) (ab : Pairing A B D) (be : Pairing B E F) (dc : Pairing D C F)
    (l : U →ₗ[ℤ] P ⊗[ℤ] T) (r : U →ₗ[ℤ] V ⊗[ℤ] Q)
    (p : P →ₗ[ℤ] V ⊗[ℤ] W) (q : Q →ₗ[ℤ] W ⊗[ℤ] T)
    (h : equivariant b A V) (k : equivariant b B W) (cup : equivariant b D P)
    (ca : Balanced b C U →ₗ[ℤ] Balanced b E Q)
    (cb : Balanced b E Q →ₗ[ℤ] Balanced b F T)
    (cd : Balanced b C U →ₗ[ℤ] Balanced b F T),
    (∀ a t c, be.pair b t (ac.pair b a c) = dc.pair b (ab.pair b a t) c) →
    (∀ x, TensorProduct.map LinearMap.id q (r x) =
      TensorProduct.assoc ℤ V W T (TensorProduct.map p LinearMap.id (l x))) →
    (∀ x, cup.val x = cupValue b ab h k (p x)) →
    IsFrontCap b ac r h ca → IsFrontCap b be q k cb → IsFrontCap b dc l cup cd →
    ∀ z, cb (ca z) = cd z


namespace Singular
attribute [local instance 2000] TensorProduct.instModule
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains

abbrev Rel (Y : TopCat.{w}) (A : Set Y) (n : ℕ) :=
  (nonnegative ℤ ℤ ⟨Y,A⟩).X n

abbrev π (Y : TopCat.{w}) (A : Set Y) (n : ℕ) :
    Chains ℤ Y n →ₗ[ℤ] Rel Y A n :=
  ((P202Specs.RelativeSingularChains.projection (chainFunctor ℤ ℤ) ⟨Y,A⟩).f n).hom

abbrev push {Y Z : TopCat.{w}} {A : Set Y} {B : Set Z}
    (f : Y ⟶ Z) (h : Set.MapsTo f A B) (n : ℕ) : Rel Y A n →ₗ[ℤ] Rel Z B n :=
  ((relativeMap (chainFunctor ℤ ℤ)
    (show (⟨Y,A⟩ : Pair) ⟶ (⟨Z,B⟩ : Pair) from ⟨f,h⟩)).f n).hom

abbrev diff (Y : TopCat.{w}) (A : Set Y) (n : ℕ) :=
  ((nonnegative ℤ ℤ ⟨Y,A⟩).d (n+1) n).hom

abbrev awPart (Y : TopCat.{w}) {p q n : ℕ} (e : p+q=n) :
    Chains ℤ Y n →ₗ[ℤ] Chains ℤ Y p ⊗[ℤ] Chains ℤ Y q :=
  (LinearMap.proj (⟨(p,q),e⟩ : P202Specs.AlexanderWhitney.Diagonal n)).comp
    (P202Specs.CupProduct.chainDiagonal ℤ Y n)

abbrev Family (Y : TopCat.{w}) (A B C : Set Y) :=
  ∀ {p q n : ℕ}, p+q=n → Rel Y A n →ₗ[ℤ] Rel Y B p ⊗[ℤ] Rel Y C q

def Represents {Y : TopCat.{w}} {A B C : Set Y} (Δ : Family Y A B C) : Prop :=
  ∀ {p q n : ℕ} (e : p+q=n) (z : Chains ℤ Y n),
    Δ e (π Y A n z) = TensorProduct.map (π Y B p) (π Y C q) (awPart Y e z)

def relativeDiagonal : Prop :=
  ∀ (Y : TopCat.{w}) (A B C : Set Y), A ⊆ B ∨ A ⊆ C →
    ∃! Δ : Family Y A B C, Represents (Y := Y) (A := A) (B := B) (C := C) Δ

def relativeNatural : Prop :=
  ∀ {Y Z : TopCat.{w}} {A B C : Set Y} {A' B' C' : Set Z}
    (f : Y ⟶ Z) (ha : Set.MapsTo f A A') (hb : Set.MapsTo f B B') (hc : Set.MapsTo f C C')
    (Δ : Family Y A B C) (Δ' : Family Z A' B' C'),
    Represents Δ → Represents Δ' →
    ∀ {p q n : ℕ} (e : p+q=n) (z : Rel Y A n),
      Δ' e (push f ha n z) = TensorProduct.map (push f hb p) (push f hc q) (Δ e z)

def relativeBoundary : Prop :=
  ∀ {Y : TopCat.{w}} {A B C : Set Y} (Δ : Family Y A B C), Represents Δ →
    ∀ (p q : ℕ) (z : Rel Y A (p+q+1)),
      Δ (p := p) (q := q) rfl (diff Y A (p+q) z) =
        TensorProduct.map (diff Y B p) LinearMap.id (Δ (p := p+1) (q := q) (by omega) z) +
          (-1 : ℤ)^p • TensorProduct.map LinearMap.id (diff Y C q)
            (Δ (p := p) (q := q+1) (by omega) z)

end Singular

namespace Cellular
open Singular
attribute [local instance 2000] TensorProduct.instModule
variable {Z : Type w} [TopologicalSpace Z] [CWStructure Z] {G : Type u} [Group G]
  {P Q R : Subcomplex Z} {a : Action G P} {d : Action G Q} {k : Action G R}

abbrev CellGroup (P : Subcomplex Z) (n : ℕ) := (CCell P).X n
abbrev cellDiff (P : Subcomplex Z) (n : ℕ) := ((CCell P).d (n+1) n).hom
abbrev toSing (i : Comparison a) (n : ℕ) :
    CellGroup P n →ₗ[ℤ] Rel (TopCat.of Z) P.carrier n := (i.e.hom.f n).hom
abbrev fromSing (i : Comparison a) (n : ℕ) :
    Rel (TopCat.of Z) P.carrier n →ₗ[ℤ] CellGroup P n := (i.e.inv.f n).hom

abbrev Parts (P Q R : Subcomplex Z) :=
  ∀ {p q n : ℕ}, p+q=n → CellGroup P n →ₗ[ℤ] CellGroup Q p ⊗[ℤ] CellGroup R q

def transfer (i : Comparison a) (j : Comparison d) (l : Comparison k)
    (Δ : Family (TopCat.of Z) P.carrier Q.carrier R.carrier) : Parts P Q R :=
  fun {p q n} e => (TensorProduct.map (fromSing j p) (fromSing l q)).comp
    ((Δ e).comp (toSing i n))

def cellularDiagonal : Prop :=
  ∀ {Z : Type w} [TopologicalSpace Z] [CWStructure Z] {G : Type u} [Group G]
    {P Q R : Subcomplex Z} {a : Action G P} {d : Action G Q} {k : Action G R}
    (i : Comparison a) (j : Comparison d) (l : Comparison k),
    P.carrier ⊆ Q.carrier ∨ P.carrier ⊆ R.carrier →
    (∀ g, (a.act g).map = (d.act g).map) → (∀ g, (a.act g).map = (k.act g).map) →
    ∃ Δ : Family (TopCat.of Z) P.carrier Q.carrier R.carrier,
      Represents Δ ∧
      let D : Parts P Q R := transfer i j l Δ
      (∀ {p q n : ℕ} (e : p+q=n) g z,
        D e (leftC a g n z) = TensorProduct.map (leftC d g p).hom (leftC k g q).hom (D e z)) ∧
      ∀ p q z, D (p := p) (q := q) rfl (cellDiff P (p+q) z) =
        TensorProduct.map (cellDiff Q p) LinearMap.id (D (p := p+1) (q := q) (by omega) z) +
          (-1 : ℤ)^p • TensorProduct.map LinearMap.id (cellDiff R q)
            (D (p := p) (q := q+1) (by omega) z)
end Cellular

namespace Framed
open KTheoryFoundations.EquivariantPrismChainsSpec
open Cellular Singular
attribute [local instance 2000] TensorProduct.instModule
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
  {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
  {P Q R : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n}
  {lp : Choices f y P} {lq : Choices f y Q} {lr : Choices f y R}

abbrev coords (i : Frame f y P ω lp) (n : ℕ) :
    CellGroup i.B n ≃ₗ[ℤ] FreeDeck y P n := (i.coord n).toIntLinearEquiv

def diagonal (i : Frame f y P ω lp) (j : Frame f y Q ω lq) (k : Frame f y R ω lr)
    (Δ : Family (TopCat.of (Space f y)) i.B.carrier j.B.carrier k.B.carrier)
    {p q n : ℕ} (e : p+q=n) :
    FreeDeck y P n →ₗ[ℤ] FreeDeck y Q p ⊗[ℤ] FreeDeck y R q :=
  (TensorProduct.map (coords j p).toLinearMap (coords k q).toLinearMap).comp
    ((transfer i.cmp j.cmp k.cmp Δ e).comp (coords i n).symm.toLinearMap)

def frontCap : Prop :=
  ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
    {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
    {P Q R : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n}
    {lp : Choices f y P} {lq : Choices f y Q} {lr : Choices f y R}
    (i : Frame f y P ω lp) (j : Frame f y Q ω lq) (k : Frame f y R ω lr),
    P.carrier ⊆ Q.carrier ∨ P.carrier ⊆ R.carrier →
    ∃ Δ : Family (TopCat.of (Space f y)) i.B.carrier j.B.carrier k.B.carrier,
      Represents Δ ∧
      (∀ {p q n} (e : p+q=n), DiagonalEquivariant y (diagonal i j k Δ e)) ∧
      (∀ p q z, diagonal i j k Δ (p := p) (q := q) rfl (i.diff (p+q) z) =
        TensorProduct.map (integral _ _ y (j.diff p)) LinearMap.id
          (diagonal i j k Δ (p := p+1) (q := q) (by omega) z) +
        (-1 : ℤ)^p • TensorProduct.map LinearMap.id (integral _ _ y (k.diff q))
          (diagonal i j k Δ (p := p) (q := q+1) (by omega) z)) ∧
      ∀ {A : System.{u,v} Y} {B : System.{u,s} Y} {K : System.{u,r} Y}
        (m : Pairing A B K) {p q n} (e : p+q=n),
        ∃! cap : equivariant y A (FreeDeck y Q p) →ₗ[ℤ]
          Balanced y B (FreeDeck y P n) →ₗ[ℤ] Balanced y K (FreeDeck y R q),
            ∀ h, IsFrontCap y m (diagonal i j k Δ e) h (cap h)
end Framed

namespace Singular
attribute [local instance 2000] TensorProduct.instModule
def relativeCoassoc : Prop :=
  ∀ {Y : TopCat.{w}} {U V W T P Q : Set Y}
    (l : Family Y U P T) (r : Family Y U V Q)
    (a : Family Y P V W) (d : Family Y Q W T),
    Represents l → Represents r → Represents a → Represents d →
    ∀ (p q t : ℕ) (x : Rel Y U (p+(q+t))),
      TensorProduct.map LinearMap.id (d (p := q) (q := t) rfl)
        (r (p := p) (q := q+t) rfl x) =
      TensorProduct.assoc ℤ (Rel Y V p) (Rel Y W q) (Rel Y T t)
        (TensorProduct.map (a (p := p) (q := q) rfl) LinearMap.id (l (Nat.add_assoc p q t) x))
end Singular

namespace Framed
open Cellular Singular KTheoryFoundations.EquivariantPrismChainsSpec
attribute [local instance 2000] TensorProduct.instModule
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
  {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
  {P : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n} {lp : Choices f y P}

abbrev S (i : Frame f y P ω lp) := Singular.Rel (TopCat.of (Space f y)) i.B.carrier

def up (i : Frame f y P ω lp) (n : ℕ) :
    FreeDeck y P n →ₗ[ℤ] S i n :=
  (toSing i.cmp n).comp (coords i n).symm.toLinearMap

def down (i : Frame f y P ω lp) (n : ℕ) :
    S i n →ₗ[ℤ] FreeDeck y P n :=
  (coords i n).toLinearMap.comp (fromSing i.cmp n)

/-- The tensor in the balanced construction uses the canonical integer
action of an abelian group. ModuleCat carries its own integer action. -/
abbrev CanonicalPart {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] :=
  U →ₗ[ℤ] V ⊗[ℤ] W

def normalize {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [a : Module ℤ U] [b : Module ℤ V] [c : Module ℤ W] (d : U →ₗ[ℤ] V ⊗[ℤ] W) :
    CanonicalPart (U := U) (V := V) (W := W) := by
  have ha := Subsingleton.elim a (AddCommGroup.toIntModule U)
  have hb := Subsingleton.elim b (AddCommGroup.toIntModule V)
  have hc := Subsingleton.elim c (AddCommGroup.toIntModule W)
  subst a b c
  exact d

def singularComparison : Prop :=
  ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
    {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
    {P Q R : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n}
    {lp : Choices f y P} {lq : Choices f y Q} {lr : Choices f y R}
    (i : Frame f y P ω lp) (j : Frame f y Q ω lq) (k : Frame f y R ω lr)
    (Δ : Family (TopCat.of (Space f y)) i.B.carrier j.B.carrier k.B.carrier),
    Represents Δ →
    ∃ (_ : ∀ n, Module (groupRing y) (S i n)) (_ : ∀ n, Module (groupRing y) (S j n))
      (_ : ∀ n, Module (groupRing y) (S k n)),
      (∀ n g (c : S i n), unitG y g • c = (leftS i.action g).f n c) ∧
      (∀ n g (c : S j n), unitG y g • c = (leftS j.action g).f n c) ∧
      (∀ n g (c : S k n), unitG y g • c = (leftS k.action g).f n c) ∧
      ∀ {p q n} (e : p+q=n), DiagonalEquivariant y (normalize (Δ e)) ∧
      ∀ {A : System.{u,v} Y} {B : System.{u,s} Y} {K : System.{u,r} Y}
        (m : Pairing A B K),
      ∃ (F : Balanced y B (FreeDeck y P n) →ₗ[ℤ] Balanced y B (S i n))
        (G : Balanced y K (S k q) →ₗ[ℤ] Balanced y K (FreeDeck y R q))
        (H : equivariant y A (FreeDeck y Q p) →+ equivariant y A (S j p))
        (cap : equivariant y A (S j p) →ₗ[ℤ] Balanced y B (S i n) →ₗ[ℤ] Balanced y K (S k q)),
        (∀ t c, F (pureTensor y B _ t c) = pureTensor y B _ t (up i n c)) ∧
        (∀ t c, G (pureTensor y K _ t c) = pureTensor y K _ t (down k q c)) ∧
        (∀ h c, (H h).val c = h.val (down j p c)) ∧
        (∀ h, IsFrontCap y m (normalize (Δ e)) h (cap h)) ∧
        ∀ h, IsFrontCap y m (diagonal i j k Δ e) h (G.comp ((cap (H h)).comp F))
end Framed

namespace Framed
open Cellular KTheoryFoundations.EquivariantPrismChainsSpec

structure Induced {Y : Type u} [TopologicalSpace Y] (y : Y) (L : System.{u,v} Y)
    {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    [Module (groupRing y) U] [Module (groupRing y) V] (m : U → V) where
  chains : Balanced y L U →ₗ[ℤ] Balanced y L V
  co : equivariant y L V →+ equivariant y L U
  onChain : ∀ a x, chains (pureTensor y L U a x) = pureTensor y L V a (m x)
  onCo : ∀ h x, (co h).val x = h.val (m x)

section
variable {Y : Type u} [TopologicalSpace Y] {y : Y} {L : System.{u,v} Y}
  {U V W T : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
  [Module (groupRing y) U] [Module (groupRing y) V]
  [Module (groupRing y) W] [Module (groupRing y) T]

def Square {f : U → V} {g : W → T} {d : U → W} {e : V → T}
    (F : Induced y L f) (G : Induced y L g) (D : Induced y L d) (E : Induced y L e) :=
  (∀ x, E.chains (F.chains x) = G.chains (D.chains x)) ∧
  (∀ h, F.co (E.co h) = D.co (G.co h))

def Retracts {f : U → V} {g : V → U} {d : U → W} {e : T → U} {h : W → U} {k : U → T}
    (F : Induced y L f) (G : Induced y L g) (D : Induced y L d) (E : Induced y L e)
    (H : Induced y L h) (K : Induced y L k) :=
  (∀ z, G.chains (F.chains z) = H.chains (D.chains z) + E.chains (K.chains z) + z) ∧
  (∀ a, F.co (G.co a) = D.co (H.co a) + K.co (E.co a) + a)
end

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
  {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
  {P : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n} {lp : Choices f y P}

def inCoords (i : Frame f y P ω lp) (n m : ℕ)
    (a : CellGroup i.B n →ₗ[ℤ] CellGroup i.B m) :=
  (coords i m).toLinearMap.comp (a.comp (coords i n).symm.toLinearMap)

/-- Both coefficient comparisons, including the bottom degree via the complex shape. -/
def coefficientHomotopies : Prop :=
  ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
    {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
    {P : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n} {lp : Choices f y P}
    (i : Frame f y P ω lp) (L : System.{u,v} Y),
    ∃ _ : ∀ n, Module (groupRing y) (S i n),
    (∀ n g (c : S i n), unitG y g • c = (leftS i.action g).f n c) ∧
    ∃ (F : ∀ n, Induced y L (up i n)) (G : ∀ n, Induced y L (down i n))
      (D : ∀ n m, Induced y L (inCoords i n m ((CCell i.B).d n m).hom))
      (E : ∀ n m, Induced y L (show S i n → S i m from ((Sing i.B).d n m).hom))
      (H : ∀ n m, Induced y L (inCoords i n m (i.cmp.e.homotopyHomInvId.hom n m).hom))
      (K : ∀ n m, Induced y L (show S i n → S i m from (i.cmp.e.homotopyInvHomId.hom n m).hom)),
      (∀ n m, Square (F n) (F m) (D n m) (E n m)) ∧
      (∀ n m, Square (G n) (G m) (E n m) (D n m)) ∧
      ∀ n, let u := (ComplexShape.down ℕ).next n
           let v := (ComplexShape.down ℕ).prev n
           Retracts (F n) (G n) (D n u) (D v n) (H u n) (H n v) ∧
           Retracts (G n) (F n) (E n u) (E v n) (K u n) (K n v)
end Framed

/-- In the coordinates of the regular fibre, left-module duality uses inversion. -/
def regularDual : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    (C : Type w) [AddCommGroup C] [Module (groupRing b) C],
    ∃ e : (equivariant b (regular b) C) ≃+ (C →ₗ[groupRing b] groupRing b),
      ∀ f c, e f c = bar (loopCoords b (f.val c))


namespace Singular
open Framed CategoryTheory
attribute [local instance 2000] TensorProduct.instModule

def projectionFormula : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
    {Y Z : TopCat.{w}} {U V W : Set Y} {U' V' W' : Set Z}
    (f : Y ⟶ Z) (hu : Set.MapsTo f U U') (hv : Set.MapsTo f V V') (hw : Set.MapsTo f W W')
    (Δ : Family Y U V W) (Δ' : Family Z U' V' W'), Represents Δ → Represents Δ' →
    ∀ {p q n} (e : p+q=n)
      [Module (groupRing b) (Rel Y U n)] [Module (groupRing b) (Rel Y V p)]
      [Module (groupRing b) (Rel Y W q)] [Module (groupRing b) (Rel Z U' n)]
      [Module (groupRing b) (Rel Z V' p)] [Module (groupRing b) (Rel Z W' q)]
      (m : Pairing A B K) (h : equivariant b A (Rel Y V p)) (h' : equivariant b A (Rel Z V' p))
      (F : Balanced b B (Rel Y U n) →ₗ[ℤ] Balanced b B (Rel Z U' n))
      (G : Balanced b K (Rel Y W q) →ₗ[ℤ] Balanced b K (Rel Z W' q))
      (c : Balanced b B (Rel Y U n) →ₗ[ℤ] Balanced b K (Rel Y W q))
      (c' : Balanced b B (Rel Z U' n) →ₗ[ℤ] Balanced b K (Rel Z W' q)),
      (∀ a z, F (pureTensor b B _ a z) = pureTensor b B _ a (push f hu n z)) →
      (∀ a z, G (pureTensor b K _ a z) = pureTensor b K _ a (push f hw q z)) →
      (∀ x, h.val x = h'.val (push f hv p x)) →
      IsFrontCap b m (normalize (Δ e)) h c → IsFrontCap b m (normalize (Δ' e)) h' c' →
      ∀ z, c' (F z) = G (c z)

def productFormula : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) {A B C D E F : System.{u,v} X}
    {Y : TopCat.{w}} {U V W T P Q : Set Y}
    (l : Family Y U P T) (r : Family Y U V Q)
    (a : Family Y P V W) (d : Family Y Q W T),
    Represents l → Represents r → Represents a → Represents d →
    ∀ (p q t : ℕ)
      [Module (groupRing b) (Rel Y U (p+(q+t)))] [Module (groupRing b) (Rel Y V p)]
      [Module (groupRing b) (Rel Y W q)] [Module (groupRing b) (Rel Y T t)]
      [Module (groupRing b) (Rel Y P (p+q))] [Module (groupRing b) (Rel Y Q (q+t))]
      (ac : Pairing A C E) (ab : Pairing A B D) (be : Pairing B E F) (dc : Pairing D C F)
      (h : equivariant b A (Rel Y V p)) (k : equivariant b B (Rel Y W q))
      (cup : equivariant b D (Rel Y P (p+q)))
      (ca : Balanced b C (Rel Y U (p+(q+t))) →ₗ[ℤ] Balanced b E (Rel Y Q (q+t)))
      (cb : Balanced b E (Rel Y Q (q+t)) →ₗ[ℤ] Balanced b F (Rel Y T t))
      (cd : Balanced b C (Rel Y U (p+(q+t))) →ₗ[ℤ] Balanced b F (Rel Y T t)),
      (∀ x y z, be.pair b y (ac.pair b x z) = dc.pair b (ab.pair b x y) z) →
      (∀ x, cup.val x = cupValue b ab h k (normalize (a (p := p) (q := q) rfl) x)) →
      IsFrontCap b ac (normalize (r (p := p) (q := q+t) rfl)) h ca →
      IsFrontCap b be (normalize (d (p := q) (q := t) rfl)) k cb →
      IsFrontCap b dc (normalize (l (Nat.add_assoc p q t))) cup cd →
      ∀ z, cb (ca z) = cd z

end Singular

namespace Framed
open KTheoryFoundations.EquivariantPrismChainsSpec
def liftMap {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (y : Y) (g : C(W,Y)) (t : C(Z,W)) : C(Space (g.comp t) y,Space g y) :=
  ⟨fun z => ⟨(t z.val.1,z.val.2),z.property⟩,
    ((t.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

def pullbackMap : Prop :=
  ∀ {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [CWStructure Z] [CWStructure W] (y : Y) (g : C(W,Y)) (t : C(Z,W))
    [CWStructure (Space (g.comp t) y)] [CWStructure (Space g y)]
    {P : Subcomplex Z} {Q : Subcomplex W} {ω η : ∀ n, DiskOrientation.{u} n}
    {lp : Choices (g.comp t) y P} {lq : Choices g y Q}
    (i : Frame (g.comp t) y P ω lp) (j : Frame g y Q η lq),
    Set.MapsTo t P.carrier Q.carrier →
    ∃ h : Set.MapsTo (liftMap y g t) i.B.carrier j.B.carrier,
      (∀ s z, liftMap y g t ((i.action.act s).map z) =
        (j.action.act s).map (liftMap y g t z)) ∧
      ∀ [_mi : ∀ n, Module (groupRing y) (S i n)] [_mj : ∀ n, Module (groupRing y) (S j n)],
      (∀ n s (c : S i n), unitG y s • c = (leftS i.action s).f n c) →
      (∀ n s (c : S j n), unitG y s • c = (leftS j.action s).f n c) →
      ∀ (L : System.{u,v} Y) (n : ℕ), Nonempty (Induced y L (show S i n → S j n from
        Singular.push (TopCat.ofHom (liftMap y g t)) h n))
end Framed

namespace Singular
open Framed
attribute [local instance 2000] TensorProduct.instModule

def boundaryFormula : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X)
    {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
    {Y : TopCat.{w}} {U V W : Set Y} (Δ : Family Y U V W), Represents Δ →
    ∀ (p q : ℕ)
      [Module (groupRing b) (Rel Y U (p+q))] [Module (groupRing b) (Rel Y V p)]
      [Module (groupRing b) (Rel Y W q)] [Module (groupRing b) (Rel Y U (p+q+1))]
      [Module (groupRing b) (Rel Y V (p+1))] [Module (groupRing b) (Rel Y W (q+1))]
      (m : Pairing A B K) (h : equivariant b A (Rel Y V p)) (dh : equivariant b A (Rel Y V (p+1)))
      (D : Balanced b B (Rel Y U (p+q+1)) →ₗ[ℤ] Balanced b B (Rel Y U (p+q)))
      (E : Balanced b K (Rel Y W (q+1)) →ₗ[ℤ] Balanced b K (Rel Y W q))
      (c : Balanced b B (Rel Y U (p+q)) →ₗ[ℤ] Balanced b K (Rel Y W q))
      (cl : Balanced b B (Rel Y U (p+q+1)) →ₗ[ℤ] Balanced b K (Rel Y W q))
      (cr : Balanced b B (Rel Y U (p+q+1)) →ₗ[ℤ] Balanced b K (Rel Y W (q+1))),
      (∀ a z, D (pureTensor b B _ a z) = pureTensor b B _ a (diff Y U (p+q) z)) →
      (∀ a z, E (pureTensor b K _ a z) = pureTensor b K _ a (diff Y W q z)) →
      (∀ x, dh.val x = h.val (diff Y V p x)) →
      IsFrontCap b m (normalize (Δ (p := p) (q := q) rfl)) h c →
      IsFrontCap b m (normalize (Δ (p := p+1) (q := q) (n := p+q+1) (by omega))) dh cl →
      IsFrontCap b m (normalize (Δ (p := p) (q := q+1) (n := p+q+1) (by omega))) h cr →
      ∀ z, c (D z) = cl z + (-1 : ℤ)^p • E (cr z)
end Singular
end IndexGeometry.TOP08.LocalSpec
