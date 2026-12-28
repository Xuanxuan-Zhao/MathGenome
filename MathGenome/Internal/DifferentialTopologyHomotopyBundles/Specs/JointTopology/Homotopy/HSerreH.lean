import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFilteredNatural

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open JointTopology.HPages JointTopology.LocalSystems JointTopology.Compare
open JointTopology.LocalHomology
universe u v
namespace JointTopology.Homotopy.HSerreH
open HCG HCG.Spec HReplacements.Spec HFiberSystem.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

structure Base where
  E : TopCat.{u}
  B : TopCat.{u}
  [ge : Generated E]
  [gb : Generated B]
  [cw : CWStructure B]
  s : C(E,B)
  serre : C1_5.Spec.IsSerreFibration s
  dim : ℕ
  full : skeletonLT B (dim+1) = Set.univ

attribute [instance] Base.ge Base.gb Base.cw
variable (M : Type v) [AddCommGroup M] (X : Base.{u})
abbrev space := TopCat.of (mappingPath X.s)
abbrev K := ordinaryFunctor ℤ M
abbrev Cx := (K M).obj (space X)
def inc (p : ℕ) : (HLayer.layer X.s p).space ⟶ space X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
def fil (p n : ℤ) : AddSubgroup ((Cx M X).X n) :=
  if p < 0 then ⊥ else (((K M).map (inc X p.toNat)).f n).hom.toAddMonoidHom.range

structure Bounds : Prop where
  mono : ∀ {p q}, p ≤ q → ∀ n, fil M X p n ≤ fil M X q n
  stable : ∀ p n m, fil M X p n ≤ (fil M X p m).comap ((Cx M X).d n m).hom.toAddMonoidHom
  full : ∀ p : ℤ, X.dim ≤ p → ∀ n, fil M X p n = ⊤

def sequence (h : Bounds M X) : FilteredChain.{max u v} where
  C n := (Cx M X).X n
  d n m _ := ((Cx M X).d n m).hom.toAddMonoidHom
  dd n m k _ _ x := by
    change ((Cx M X).d n m ≫ (Cx M X).d m k) x = 0
    rw [d_comp_d]; rfl
  F := fil M X
  mono := h.mono
  preserves p n m _ := h.stable p n m
  lo := 0
  hi := X.dim
  below p hp n := by simp [fil,hp]
  above := h.full

abbrev emptyPair (B : TopCat.{u}) : Pair.{u} := ⟨B,∅⟩
def baseMap {B Y : TopCat.{u}} (b : C(B,Y)) : emptyPair B ⟶ emptyPair Y :=
  ⟨TopCat.ofHom b,fun _ h => h.elim⟩

abbrev Htot (n : ℤ) := ((K M).obj X.E).homology n
abbrev Rules := pairsType.{0,max u v,u}

def Reads (bounds : Bounds M X) (short : space X ⟶ X.E)
    (abut : ∀ n, (sequence M X bounds).homology n ≃+ Htot M X n) : Prop :=
  ∀ n (z : (sequence M X bounds).cycles n),
    ∃ c : (Cx M X).cycles n, (Cx M X).iCycles n c = z.val ∧
      abut n (QuotientAddGroup.mk z) =
        homologyMap ((K M).map short) n ((Cx M X).homologyπ n c)

def Stages (bounds : Bounds M X) (short : space X ⟶ X.E)
    (abut : ∀ n, (sequence M X bounds).homology n ≃+ Htot M X n) : Prop :=
  ∀ (p : ℕ) (n : ℤ) (y : Htot M X n),
    (abut n).symm y ∈ (sequence M X bounds).imageFiltration p n ↔
      ∃ z, homologyMap ((K M).map (inc X p ≫ short)) n z = y

def Local (r : Rules.{u,v}) (T : Moves X.s) (h : ∀ q, HA X.s T M q) (p q : ℕ) :=
  (chains r (emptyPair X.B) (system (h q))).homology p

def Second (r : Rules.{u,v}) (bounds : Bounds M X) (T : Moves X.s)
    (h : ∀ q, HA X.s T M q) :=
  ∀ p q : ℕ, (sequence M X bounds).E 2 p ((p : ℤ)+q) ≃+ Local M X r T h p q

def Abut (h : Bounds M X) := ∀ n, (sequence M X h).homology n ≃+ Htot M X n
def Valid (h : Bounds M X) (a : Abut M X h) : Prop :=
  (∃ short : space X ⟶ X.E, (∀ x, short x = pathSource X.s x) ∧
    Reads M X h short a ∧ Stages M X h short a) ∧
  ∀ r p n : ℤ, 1 ≤ r → p < 0 ∨ n < p → Subsingleton ((sequence M X h).E r p n)

variable {M}
def Natural (r : Rules.{u,v}) (h : ∀ X : Base.{u}, Bounds M X)
    (a : ∀ X, Abut M X (h X)) (T : ∀ X : Base.{u}, Moves X.s)
    (act : ∀ (X : Base.{u}) q, HA X.s (T X) M q)
    (j : ∀ X, Second M X r (h X) (T X) (act X))
    (X Y : Base.{u})
    (e : C(X.E,Y.E)) (b : C(X.B,Y.B)) (w : ∀ x, Y.s (e x) = b (X.s x)) : Prop :=
  ∃ (G : space X ⟶ space Y) (g : (sequence M X (h X)).FilteredMap (sequence M Y (h Y)))
    (f : ∀ i p n, (sequence M X (h X)).E i p n →+ (sequence M Y (h Y)).E i p n),
    (∀ n x, g.f n x = (((K M).map G).f n) x) ∧
    (∀ i p n (x : (sequence M X (h X)).Z i p n), f i p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (g.onZ i p n x)) ∧
    (∀ i p n s m hs hm y, f i s m ((sequence M X (h X)).differential i p n s m hs hm y) =
      (sequence M Y (h Y)).differential i p n s m hs hm (f i p n y)) ∧
    (∀ n (z : (sequence M X (h X)).cycles n), ∃ y : (sequence M Y (h Y)).cycles n, y.val = g.f n z.val ∧
      a Y n (QuotientAddGroup.mk y) =
        homologyMap ((K M).map (TopCat.ofHom e)) n (a X n (QuotientAddGroup.mk z))) ∧
    ∀ q : ℕ, ∃ (F : ∀ x, C(hofib X.s x,hofib Y.s (b x)))
      (a : system (act X q) ⟶ pullback (TopCat.ofHom b) (system (act Y q))),
      (∀ x y, F x y = image X.s Y.s e b w y) ∧
      (∀ x, a.app ⟨x⟩ = (H M q).map (TopCat.ofHom (F x))) ∧
      ∀ (p : ℕ) z, j Y p q (f 2 p ((p : ℤ)+q) z) =
        homologyMap (cov r (baseMap (B := X.B) (Y := Y.B) b) a) p (j X p q z)

def result : Prop :=
  FilteredChain.boundedFiltrations.{max u v} ∧
  ∃ r : Rules.{u,v}, ∀ (M : Type v) [AddCommGroup M],
    ∃ (h : ∀ X : Base.{u}, Bounds M X) (a : ∀ X, Abut M X (h X))
      (T : ∀ X : Base.{u}, Moves X.s) (act : ∀ (X : Base.{u}) q, HA X.s (T X) M q)
      (j : ∀ X, Second M X r (h X) (T X) (act X)),
      (∀ X, Valid M X (h X) (a X) ∧ Correct X.s (T X)) ∧
      ∀ (X Y : Base.{u}) (e : C(X.E,Y.E)) (b : C(X.B,Y.B))
        (w : ∀ x, Y.s (e x) = b (X.s x)), Natural r h a T act j X Y e b w
end JointTopology.Homotopy.HSerreH
