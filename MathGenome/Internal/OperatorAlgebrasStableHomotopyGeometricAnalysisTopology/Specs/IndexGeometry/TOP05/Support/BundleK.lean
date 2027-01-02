import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.BundleKSpec
universe u
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

abbrev Pair (𝕜 : Type) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] :=
  PlaneBundle 𝕜 X × PlaneBundle 𝕜 X

def emptyPair (𝕜 : Type) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] : Pair 𝕜 X :=
  (.trivial 𝕜 X 0, .trivial 𝕜 X 0)

def plusPair (a b : Pair 𝕜 X) : Pair 𝕜 X :=
  (a.1.sum b.1, a.2.sum b.2)

def Stable (a b : Pair 𝕜 X) : Prop :=
  ∃ D : PlaneBundle 𝕜 X, Nonempty (((a.1.sum b.2).sum D).Iso ((b.1.sum a.2).sum D))

/-- Presentation by stable cross sums in the category of abelian groups.
The remaining rules impose the formal difference calculus. -/
inductive Rel : Pair 𝕜 X → Pair 𝕜 X → Prop
  | stable {a b} : Stable a b → Rel a b
  | refl (a) : Rel a a
  | symm {a b} : Rel a b → Rel b a
  | trans {a b c} : Rel a b → Rel b c → Rel a c
  | add {a b c d} : Rel a b → Rel c d → Rel (plusPair a c) (plusPair b d)
  | neg {a b} : Rel a b → Rel a.swap b.swap
  | assoc (a b c) : Rel (plusPair (plusPair a b) c) (plusPair a (plusPair b c))
  | comm (a b) : Rel (plusPair a b) (plusPair b a)
  | unit (a) : Rel (plusPair (emptyPair 𝕜 X) a) a
  | cancel (a) : Rel (plusPair a.swap a) (emptyPair 𝕜 X)
  | diff (E F : PlaneBundle 𝕜 X) :
      Rel (E,F) (plusPair (E,.trivial 𝕜 X 0) (.trivial 𝕜 X 0,F))
  | sum (E F : PlaneBundle 𝕜 X) :
      Rel (E.sum F,.trivial 𝕜 X 0) (plusPair (E,.trivial 𝕜 X 0) (F,.trivial 𝕜 X 0))
  | iso {E F : PlaneBundle 𝕜 X} : E.Iso F → Rel (E,.trivial 𝕜 X 0) (F,.trivial 𝕜 X 0)

def pairSetoid (𝕜 : Type) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] : Setoid (Pair 𝕜 X) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

def Group (𝕜 : Type) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] :=
  Quotient (pairSetoid 𝕜 X)

def mk (a : Pair 𝕜 X) : Group 𝕜 X := Quotient.mk _ a

instance : Zero (Group 𝕜 X) := ⟨mk (emptyPair 𝕜 X)⟩
instance : Add (Group 𝕜 X) := ⟨Quotient.map₂ plusPair (fun _ _ h _ _ k => Rel.add h k)⟩
instance : Neg (Group 𝕜 X) := ⟨Quotient.map Prod.swap (fun _ _ h => Rel.neg h)⟩

instance groupStructure : AddCommGroup (Group 𝕜 X) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound (Rel.assoc a b c)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (Rel.comm a b)
  zero_add := by
    rintro ⟨a⟩
    exact Quotient.sound (Rel.unit a)
  add_zero := by
    rintro ⟨a⟩
    exact Quotient.sound ((Rel.comm a _).trans (Rel.unit a))
  neg_add_cancel := by
    rintro ⟨a⟩
    exact Quotient.sound (Rel.cancel a)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem rank_sum (E F : PlaneBundle 𝕜 X) (x : X) :
    (E.sum F).rank x = E.rank x + F.rank x := by
  change Module.finrank 𝕜 ((E.part (E.rank x)).F × (F.part (F.rank x)).F) = _
  rw [Module.finrank_prod]
  exact congrArg₂ Nat.add (E.dimension _) (F.dimension _)

theorem rank_iso {E F : PlaneBundle 𝕜 X} (e : E.Iso F) (x : X) : E.rank x = F.rank x := by
  let l : E.Fiber x ≃ₗ[𝕜] F.Fiber x :=
    { e.hom.linear x with invFun := e.inv.linear x, left_inv := e.left x, right_inv := e.right x }
  let c (D : PlaneBundle 𝕜 X) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 (D.part (D.rank x)).F
      (D.part (D.rank x)).E ⟨x,rfl⟩).toLinearEquiv
  exact (E.dimension _).symm.trans (((c E).symm.trans (l.trans (c F))).finrank_eq.trans
    (F.dimension _))

def virtualRank (x : X) (a : Pair 𝕜 X) : ℤ := (a.1.rank x : ℤ) - a.2.rank x

theorem rank_add (x : X) (a b : Pair 𝕜 X) :
    virtualRank x (plusPair a b) = virtualRank x a + virtualRank x b := by
  simp only [virtualRank, plusPair, rank_sum, Nat.cast_add]
  omega

theorem rank_neg (x : X) (a : Pair 𝕜 X) : virtualRank x a.swap = -virtualRank x a := by
  simp [virtualRank]

theorem rank_empty (x : X) : virtualRank x (emptyPair 𝕜 X) = 0 := by
  simp [virtualRank, emptyPair]

theorem rank_rel (x : X) {a b : Pair 𝕜 X} (h : Rel a b) :
    virtualRank x a = virtualRank x b := by
  induction h with
  | stable h =>
    obtain ⟨D, ⟨e⟩⟩ := h
    have he := rank_iso e x
    simp only [rank_sum] at he
    unfold virtualRank
    omega
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | add _ _ i j => rw [rank_add, rank_add, i, j]
  | neg _ i => rw [rank_neg, rank_neg, i]
  | assoc => simp only [rank_add, add_assoc]
  | comm => simp only [rank_add, add_comm]
  | unit => rw [rank_add, rank_empty, zero_add]
  | cancel => rw [rank_add, rank_empty, rank_neg, neg_add_cancel]
  | diff | sum =>
    rw [rank_add]
    simp [virtualRank, rank_sum, PlaneBundle.trivial, sub_eq_add_neg]
  | iso e => simp only [virtualRank, rank_iso e x]

def rankAt (𝕜 : Type) [RCLike 𝕜] (x : X) : Group 𝕜 X →+ ℤ where
  toFun := Quotient.lift (virtualRank x) (fun _ _ h => rank_rel x h)
  map_zero' := rank_empty x
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    exact rank_add x a b

def ofBundle (E : PlaneBundle 𝕜 X) : Group 𝕜 X := mk (E, .trivial 𝕜 X 0)

/-- Restriction to a point, represented by the virtual dimension times the line. -/
def evaluation (𝕜 : Type) [RCLike 𝕜] (x : X) : Group 𝕜 X →+ Group 𝕜 Unit where
  toFun a := rankAt 𝕜 x a • ofBundle (.trivial 𝕜 Unit 1)
  map_zero' := by simp
  map_add' := by intros; rw [map_add, add_smul]

abbrev reduced (𝕜 : Type) [RCLike 𝕜] (B : BasedSpace.{u}) :=
  ↥(evaluation 𝕜 B.point).ker

open Classical in
def pairSpace (A : Set X) (_h : IsClosed A) : BasedSpace.{u} :=
  if h : A.Nonempty then based (Quot (collapseRel (· ∈ A))) (Quot.mk _ h.choose)
  else Spaces.plus (TopCat.of X)

def suspended (r : ℕ) (B : BasedSpace.{u}) := suspension^[r] B

abbrev relative (𝕜 : Type) [RCLike 𝕜] [CompactSpace X] [T2Space X]
    (A : Set X) (h : IsClosed A) := reduced 𝕜 (pairSpace A h)

abbrev negative (𝕜 : Type) [RCLike 𝕜] [CompactSpace X] [T2Space X]
    (r : ℕ) (A : Set X) (h : IsClosed A) := reduced 𝕜 (suspended r (pairSpace A h))

abbrev K0 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] := Group ℂ X
abbrev KO0 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] := Group ℝ X

/-- Choose k = max(q,0), so the suspended degree is q - 2k. -/
abbrev reducedKU (q : ℤ) (B : BasedSpace.{u}) :=
  reduced ℂ (suspended q.natAbs B)

def compactification (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] :=
  based (OnePoint Y) OnePoint.infty

abbrev compactSupport (q : ℤ) (Y : Type u) [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] := reducedKU q (compactification Y)
def PairType := BundleSpec.signature (@Pair.{u})
def emptyPairType := BundleSpec.signature (@emptyPair.{u})
def plusPairType := BundleSpec.signature (@plusPair.{u})
def StableType := BundleSpec.signature (@Stable.{u})
def RelValue := @Rel.{u}
def RelType := BundleSpec.signature (@Rel.{u})
def pairSetoidType := BundleSpec.signature (@pairSetoid.{u})
def GroupType := BundleSpec.signature (@Group.{u})
def mkType := BundleSpec.signature (@mk.{u})
def groupStructureType := BundleSpec.signature (@groupStructure.{u})
def virtualRankType := BundleSpec.signature (@virtualRank.{u})
def rankAtType := BundleSpec.signature (@rankAt.{u})
def ofBundleType := BundleSpec.signature (@ofBundle.{u})
def evaluationType := BundleSpec.signature (@evaluation.{u})
def reducedType := BundleSpec.signature (@reduced.{u})
def pairSpaceType := BundleSpec.signature (@pairSpace.{u})
def suspendedType := BundleSpec.signature (@suspended.{u})
def relativeType := BundleSpec.signature (@relative.{u})
def negativeType := BundleSpec.signature (@negative.{u})
def K0Type := BundleSpec.signature (@K0.{u})
def KO0Type := BundleSpec.signature (@KO0.{u})
def reducedKUType := BundleSpec.signature (@reducedKU.{u})
def compactificationType := BundleSpec.signature (@compactification.{u})
def compactSupportType := BundleSpec.signature (@compactSupport.{u})
end IndexGeometry.TOP05.BundleKSpec
