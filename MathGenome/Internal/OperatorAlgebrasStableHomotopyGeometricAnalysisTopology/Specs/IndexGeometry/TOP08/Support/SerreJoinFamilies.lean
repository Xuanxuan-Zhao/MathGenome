import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickFibre

noncomputable section
open scoped unitInterval
open Classical Convexity
open P202Specs.SingularChains (face simplexEquiv faceInclusion chainMap)
namespace IndexGeometry.TOP08.SerreJoin.Families
open DualCells ThickCap Simplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
variable {i j : ℕ} (R : C(P,Y))

def constants (i : ℕ) : C(P,C(D i,Y)) :=
  ⟨fun x => .const _ (R x), ContinuousMap.continuous_const'.comp R.continuous⟩

abbrev Family (b : S Y i) := ThickFibre.Fibre (constants R i) (eval b)
def start (b : S Y i) : C(Family R b,P) := ThickFibre.forget _ _

def reindex (b : S Y (i+1)) (a : Fin (i+2)) :
    C(Family R b,Family R (face a b)) := by
  let g : C(C(D (i+1),Y),C(D i,Y)) :=
    ⟨fun f => f.comp (faceInclusion a), ContinuousMap.continuous_precomp _⟩
  refine ⟨fun z => ⟨⟨(z.val.val.1,g.comp z.val.val.2),?_⟩,?_⟩,?_⟩
  · exact congrArg g z.val.property
  · exact congrArg g (show z.val.val.2 1 = eval b from z.property)
  · exact Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.subtype_val.fst.prodMk
        ((ContinuousMap.continuous_postcomp g).comp continuous_subtype_val.subtype_val.snd)) _) _

def join (u : D i) (w : D j) (t : I) : D (i+j+1) :=
  convexCombPair t.val (1-t.val) t.property.1 (sub_nonneg.mpr t.property.2)
    (by ring) (StdSimplex.map (left i j) u) (StdSimplex.map (right i j) w)

abbrev over (b : S Y i) (j : ℕ) := {s : Simplex R i j // s.σ = b}

structure Encoding where
  pack : ∀ {i j} (b : S Y i), S (Family R b) j ≃ over R b j
  tau : ∀ {i j} (b : S Y i) (s : S (Family R b) j),
    (pack b s).val.τ = mapped (start R b) s
  path : ∀ {i j} (b : S Y i) (s : S (Family R b) j) (u : D i) (w : D j) (t : I),
    eval (pack b s).val.θ (join u w t) = (eval s w).val.val.2 t u
  vert : ∀ {i j} (b : S Y i) (s : S (Family R b) (j+1)) (a : Fin (j+2)),
    vFace a (pack b s).val = (pack b (face a s)).val
  horiz : ∀ {i j} (b : S Y (i+1)) (s : S (Family R b) j) (a : Fin (i+2)),
    hFace a (pack b s).val = (pack (face a b) (mapped (reindex R b a) s)).val

variable {R} (E : Encoding R) (B : Set P)
def insert (b : S Y i) (j : ℕ) : ZChain (Family R b) j →+ J R B i j :=
  extend fun s => gen B (E.pack b s).val

abbrev push {X W : Type} [TopologicalSpace X] [TopologicalSpace W] (f : C(X,W)) (n : ℕ) :
    ZChain X n →ₗ[ℤ] ZChain W n := ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom

structure Laws : Prop where
  single : ∀ {i j} (b : S Y i) (s : S (Family R b) j),
    insert E B b j (Finsupp.single s 1) = gen B (E.pack b s).val
  span : ∀ {i j} (x : J R B i j), ∃ (T : Finset (S Y i)) (z : ∀ b : S Y i, ZChain (Family R b) j),
    x = ∑ b ∈ T, insert E B b j (z b)
  independent : ∀ {i j} (T : Finset (S Y i)) (z : ∀ b : S Y i, ZChain (Family R b) j),
    (∑ b ∈ T, insert E B b j (z b)) = 0 ↔ ∀ b ∈ T, supported (start R b ⁻¹' B) (z b)
  vertical : ∀ {i j} (b : S Y i) (z : ZChain (Family R b) (j+1)),
    v R B i j (insert E B b _ z) = (-1 : ℤ)^i • insert E B b j (bd _ j z)
  horizontal : ∀ {i j} (b : S Y (i+1)) (z : ZChain (Family R b) j),
    h R B i j (insert E B b j z) =
      ∑ a : Fin (i+2), (-1 : ℤ)^a.val • insert E B (face a b) j (push (reindex R b a) j z)
  augmentation : ∀ {j} (b : S Y 0) (z : ZChain (Family R b) j),
    supported B (ε R B j (insert E B b j z) - push (start R b) j z)

def presentation : Prop := ∀ {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
  (R : C(P,Y)), (∀ i j, Topology.IsQuotientMap
    (fun p : D i × D j × I => join p.1 p.2.1 p.2.2)) ∧ ∃ E : Encoding R, ∀ B, Laws E B

def FamilyType := Expected.signature (@Family)
def startType := Expected.signature (@start)
def reindexType := Expected.signature (@reindex)
def insertType := Expected.signature (@insert)
end IndexGeometry.TOP08.SerreJoin.Families
