import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.UniversalCoverChainModel

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex)
open Top03.UniversalCoverDeckAction Top03Specs.UniversalCoverChainModel
open Top03Specs.LocalSingular (vertex postcompose)
open Top03Specs.LocalSystem (transport)
open JointTopology.LocalSystems hiding transport
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JointTopology.Homotopy.HSingLocalCover
universe u v

variable {P Q : Pair.{u}} {b : P.space}
abbrev Lift {n : ℕ} (b : P.space) (s : Simplex P.space n) :=
  Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s
abbrev unitChain {n : ℕ} (t : Simplex (CoverCat b) n) : CoverChains b n :=
  Finsupp.single t 1

variable (M : Models.{u,v} b) (L : integral.{v,u} P.space)

/-- Presentation of the relative tensor by killing all pure tensors supported
on simplices in the full preimage. The TOP-03 factors are in reverse order. -/
def relations (n : ℕ) : Submodule ℤ (tensorTerm M.actions L n) :=
  Submodule.span ℤ {x | ∃ (s : Simplex P.space n) (_ : inside P s)
    (t : Lift (P := P) b s) (a : V b L),
    Top03Specs.UniversalCoverChainModel.pure M.actions L (unitChain (P := P) t.val) a = x}

def annihilator (n : ℕ) : Submodule ℤ (homTerm M.actions L n) where
  carrier := {h | ∀ (s : Simplex P.space n), inside P s →
    ∀ t : Lift (P := P) b s, h (unitChain (P := P) t.val) = 0}
  zero_mem' := by intros s _ t; rfl
  add_mem' := by intro x y hx hy s hs t; simp [hx s hs t, hy s hs t]
  smul_mem' := by intro k x hx s hs t; simp [hx s hs t]

abbrev dotTensor {n : ℕ} (a : V b L) (c : CoverChains b n) :=
  (relations (P := P) M L n).mkQ (Top03Specs.UniversalCoverChainModel.pure M.actions L c a)

abbrev project {R : Type*} [CommRing R] (P : Pair.{u}) (L : System.{_,v} R P.space) (n : ℕ) := (supported P L n).mkQ

structure Relative where
  chains : ∀ n, (tensorTerm M.actions L n ⧸ relations (P := P) M L n) ≃+ RelativeChain P L n
  cochains : ∀ n, RelativeCochain P L n ≃+ ↥(annihilator (P := P) M L n)
  send : ∀ n (s : Simplex P.space n) (t : Lift (P := P) b s) (p : PathClass b (vertex s 0)),
    (pathPoint p).val = vertex t.val 0 → ∀ a : V b L,
    chains n (dotTensor (P := P) M L a (unitChain (P := P) t.val)) =
      (project P L n) (generator L s (transport L p a))
  eval : ∀ n (s : Simplex P.space n) (t : Lift (P := P) b s) (p : PathClass b (vertex s 0)),
    (pathPoint p).val = vertex t.val 0 → ∀ z,
    (cochains n z).val (unitChain (P := P) t.val) = (transport L p).symm (z.val s)
  differential : ∀ n (c : CoverChains b (n+1)) (a : V b L),
    relativeBoundary P L n (chains (n+1) (dotTensor (P := P) M L a c)) =
    chains n (dotTensor (P := P) M L a (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat b) n c))
  codifferential : ∀ n z (c : CoverChains b (n+1)),
    (cochains (n+1) (relativeCoboundary P L n z)).val c =
    (cochains n z).val (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat b) n c)

def comparisonType : Prop :=
  ∀ (P : Pair.{u}) [CWStructure P.space] [ConnectedSpace P.space] (b : P.space),
    Nonempty (Models.{u,v} b) ∧
    (∀ n (s : Simplex P.space n) (p : PathClass b (vertex s 0)),
      ∃! t : Lift (P := P) b s, (pathPoint p).val = vertex t.val 0) ∧ ∀ (M : Models.{u,v} b) (L : integral.{v,u} P.space),
    Nonempty (Relative (P := P) M L)

def actionType : Prop :=
  ∀ (P : Pair.{u}) (b : P.space) (M : Models.{u,v} b) (L : integral.{v,u} P.space)
    (g : Pi1 P.space b),
    (∀ q, rightPoint q g.unop = HCover.Spec.prepend g q) ∧
    (∀ x (p : PathClass b x) a, (transport L ((pathClass g).trans p)).symm a =
      (transport L (pathClass g)).symm ((transport L p).symm a)) ∧
    ∀ n (c : CoverChains b n),
      (∀ a : V b L, dotTensor (P := P) M L a (rightChain M.continuousDeck n g.unop c) =
        dotTensor (P := P) M L (transport L (pathClass g) a) c) ∧
      ∀ h : homTerm M.actions L n, h (rightChain M.continuousDeck n g.unop c) =
        (transport L (pathClass g)).symm (h c)

def naturalType : Prop :=
  ∀ {P Q : Pair.{u}} (f : P ⟶ Q) (b : P.space)
    (M : Models.{u,v} b) (N : Models.{u,v} (f.map b))
    (L : integral.{v,u} P.space) (K : integral.{v,u} Q.space)
    (C : Relative (P := P) M L) (D : Relative (P := Q) N K)
    n (s : Simplex P.space n) (t : Lift (P := P) b s)
    (p : PathClass b (vertex s 0)), (pathPoint p).val = vertex t.val 0 →
    ∀ r : Lift (P := Q) (f.map b) (postcompose f.map s),
    (pathPoint (p.map f.map.hom)).val = vertex r.val 0 →
    (∀ (η : L ⟶ pullback f.map K) (a : V b L),
      relativePush f η n (C.chains n (dotTensor (P := P) M L a (unitChain (P := P) t.val))) =
      D.chains n (dotTensor (P := Q) N K (η.app ⟨b⟩ a) (unitChain (P := Q) r.val))) ∧
    ∀ (η : pullback f.map K ⟶ L) z,
      (C.cochains n (relativePull f η n z)).val (unitChain (P := P) t.val) =
      η.app ⟨b⟩ ((D.cochains n z).val (unitChain (P := Q) r.val))

def choicesType : Prop :=
  Top03Specs.LocalMonodromy.Monodromy.{u,v} ∧
  ∀ (X : Type u) [TopologicalSpace X] (b : X) (L : integral.{v,u} X)
    (p : ∀ x : FundamentalGroupoid X, FundamentalGroupoid.mk b ≅ x),
    ∃ (F : integral.{v,u} X) (e : F ≅ L)
      (d : ∀ x, F.obj x ≅ L.obj ⟨b⟩),
      (∀ x, e.hom.app x = (d x).hom ≫ L.map (p x).hom) ∧
      ∀ x y (f : x ⟶ y), F.map f ≫ (d y).hom =
        (d x).hom ≫ L.map ((p x).hom ≫ f ≫ (p y).inv)

end JointTopology.Homotopy.HSingLocalCover
