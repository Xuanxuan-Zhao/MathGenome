import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFilteredNatural

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular Opposite
open P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open JointTopology.HPages
universe u v
namespace JointTopology.Homotopy.HSerreCo
open HCG.Spec HReplacements.Spec HFiberSystem.Spec HFilteredNatural HLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

structure BaseMap where
  E : TopCat.{u}
  B : TopCat.{u}
  [ge : Generated E]
  [gb : Generated B]
  [cw : CWStructure B]
  s : C(E,B)
  serre : C1_5.Spec.IsSerreFibration s
  dim : ℕ
  full : skeletonLT B (dim+1) = Set.univ

attribute [instance] BaseMap.ge BaseMap.gb BaseMap.cw

variable (X Y : BaseMap.{u})
structure Square where
  e : C(X.E,Y.E)
  b : C(X.B,Y.B)
  comm : ∀ x, Y.s (e x) = b (X.s x)

def ident : Square X X := ⟨.id _, .id _, fun _ => rfl⟩
def compose {X Y Z : BaseMap.{u}} (f : Square X Y) (g : Square Y Z) : Square X Z :=
  ⟨g.e.comp f.e, g.b.comp f.b, fun x => (g.comm _).trans (congrArg g.b (f.comm x))⟩

abbrev P := TopCat.of (mappingPath X.s)
abbrev stage (p : ℤ) := TopCat.of {z : mappingPath X.s // pathProj X.s z ∈ skeletonLT X.B p.toNat}
def inclStage (p : ℤ) : stage X p ⟶ P X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
def basePair : Pair := ⟨X.B, ∅⟩
def baseArrow {X Y : BaseMap.{u}} (f : Square X Y) : basePair X ⟶ basePair Y :=
  ⟨TopCat.ofHom f.b, fun _ h => h.elim⟩

variable (M : Type v) [AddCommGroup M]
/-- Chain index i represents cohomological degree -i. -/
abbrev Co (U : TopCat.{u}) (i : ℤ) := (absC U).X (-i) →ₗ[ℤ] M
def delta (U : TopCat.{u}) (i j : ℤ) : Co M U i →+ Co M U j where
  toFun a := a.comp ((absC U).d (-j) (-i)).hom
  map_zero' := rfl
  map_add' _ _ := rfl

def pull {U V : TopCat.{u}} (f : U ⟶ V) (i : ℤ) : Co M V i →+ Co M U i where
  toFun a := a.comp (((ordinaryFunctor ℤ ℤ).map f).f (-i)).hom
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev cocycles (U : TopCat.{u}) (i : ℤ) := (delta M U i (i-1)).ker
abbrev coboundaries (U : TopCat.{u}) (i : ℤ) :=
  (delta M U (i+1) i).range.comap (cocycles M U i).subtype
abbrev Coh (U : TopCat.{u}) (i : ℤ) := cocycles M U i ⧸ coboundaries M U i

def fil (p i : ℤ) := (pull M (inclStage X (-p)) i).ker

structure Bounds : Prop where
  dd : ∀ i j k : ℤ, j = i-1 → k = j-1 → ∀ a, delta M (P X) j k (delta M (P X) i j a) = 0
  mono : ∀ {p q : ℤ}, p ≤ q → ∀ i, fil X M p i ≤ fil X M q i
  preserves : ∀ p i j : ℤ, j = i-1 → fil X M p i ≤ (fil X M p j).comap (delta M (P X) i j)
  below : ∀ p : ℤ, p < -(X.dim : ℤ) → ∀ i, fil X M p i = ⊥
  above : ∀ p : ℤ, 0 ≤ p → ∀ i, fil X M p i = ⊤

variable {X Y M}
def complex (h : Bounds X M) : FilteredChain.{max u v} where
  C := Co M (P X)
  d i j _ := delta M (P X) i j
  dd := h.dd
  F := fil X M
  mono := h.mono
  preserves := h.preserves
  lo := -(X.dim : ℤ)
  hi := 0
  below := h.below
  above := h.above

def localSystem {U : Moves X.s} {q : ℕ} (d : DA X.s U M q) : integral.{max u v,u} X.B :=
  system (V := fun b => (D M q).obj (op (TopCat.of (hofib X.s b))))
    (t := fun g => (D M q).map (TopCat.ofHom (U g.symm)).op) d

abbrev localH (a : pairsType.{0,max u v,u}) (X : BaseMap.{u}) (L : integral.{max u v,u} X.B)
    (p : ℕ) := (cochains a (basePair X) L).homology p

abbrev Second (a : pairsType.{0,max u v,u}) (h : Bounds X M) {U : Moves X.s}
    (act : ∀ q, DA X.s U M q) := ∀ p q : ℕ, (complex h).E 2 (-p) (-(p+q : ℤ)) ≃+
    ↥(localH a X (localSystem (X := X) (act q)) p)

variable (X M)
structure Sequence (a : pairsType.{0,max u v,u}) where
  h : Bounds X M
  U : Moves X.s
  correct : Correct X.s U
  act : ∀ q, DA X.s U M q
  src : P X ⟶ X.E

variable {X M} {a : pairsType.{0,max u v,u}}
def Abuts (S : Sequence X M a) : Prop :=
  (∀ r p n : ℤ, 1 ≤ r → n < p → Subsingleton ((complex S.h).E r (-p) (-n))) ∧
  (∀ z, S.src z = pathSource X.s z) ∧
  ∃ total : ∀ i, Coh M X.E i ≃+ (complex S.h).homology i,
    (∀ i (z : cocycles M X.E i), ∃ w : (complex S.h).cycles i,
      w.val = pull M S.src i z.val ∧ total i (QuotientAddGroup.mk z) = QuotientAddGroup.mk w) ∧
    ∀ p i (z : cocycles M X.E i),
      total i (QuotientAddGroup.mk z) ∈ (complex S.h).imageFiltration (-p) i ↔
        pull M (inclStage X p ≫ S.src) i z.val ∈ (delta M (stage X p) (i+1) i).range

abbrev Pages (S : Sequence X M a) (T : Sequence Y M a) :=
  ∀ r p i, (complex T.h).E r p i →+ (complex S.h).E r p i

def Natural (S : Sequence X M a) (T : Sequence Y M a) (f : Square X Y)
    (s : Second a S.h S.act) (t : Second a T.h T.act) (page : Pages S T) : Prop :=
  ∃ g : (complex T.h).FilteredMap (complex S.h),
    (∃ G : P X ⟶ P Y, (∀ z, T.src (G z) = f.e (S.src z)) ∧
      ∀ i, g.f i = pull M G i) ∧
    (∀ r p i (z : (complex T.h).Z r p i),
      page r p i (QuotientAddGroup.mk z) = QuotientAddGroup.mk (g.onZ r p i z)) ∧
    ∀ q, ∃ coeff : pullback (baseArrow f).map (localSystem (X := Y) (T.act q)) ⟶
        localSystem (X := X) (S.act q),
      (∀ x, ∃ F : C(hofib X.s x,hofib Y.s (f.b x)),
        (∀ y, F y = image X.s Y.s f.e f.b f.comm y) ∧
        coeff.app ⟨x⟩ = (D M q).map (TopCat.ofHom F).op) ∧
      ∀ p : ℕ, ∀ z, s p q (page 2 (-p) (-(p+q : ℤ)) z) =
        homologyMap (contra a (baseArrow f) coeff) p (t p q z)

def result : Prop :=
  FilteredChain.boundedFiltrations.{max u v} ∧
  ∃ a : pairsType.{0,max u v,u}, ∀ (M : Type v) [AddCommGroup M],
    ∃ (S : ∀ X : BaseMap.{u}, Sequence X M a)
      (e : ∀ X, Second a (S X).h (S X).act)
      (t : ∀ {X Y}, Square X Y → Pages (S X) (S Y)),
      (∀ X, Abuts (S X)) ∧
      (∀ {X Y} (f : Square X Y), Natural (S X) (S Y) f (e X) (e Y) (t f)) ∧
      (∀ X r p i, 2 ≤ r → ∀ z, (t (ident X)) r p i z = z) ∧
      ∀ {X Y Z} (f : Square X Y) (g : Square Y Z) r p i, 2 ≤ r → ∀ z,
        (t (compose f g)) r p i z = (t f) r p i ((t g) r p i z)
end JointTopology.Homotopy.HSerreCo
