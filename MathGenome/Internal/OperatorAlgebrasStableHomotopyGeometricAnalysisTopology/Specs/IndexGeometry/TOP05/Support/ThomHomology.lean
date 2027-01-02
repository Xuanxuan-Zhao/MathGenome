import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RankOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsSmashComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointTopology.Bundles
open P202Specs.SingularChains P202Specs.CupProduct P202.Cellular
open P202Specs.CellularChains P202Specs.RelativeSingularChains HomologicalComplex
open scoped TensorProduct DirectSum
namespace IndexGeometry.TOP05.ThomHomologySpec
open ThomLevels ComplexProjectiveSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev HZ (X : TopCat.{0}) (n : ℕ) := (homologyFunctor ℤ ℤ (n : ℤ)).obj X
def Dual (μ : NaturalCohomologyRing.{0,0} ℤ) (x : H ℤ limitSpace 2)
    (i : ℕ) (b : HZ limitSpace (2*(i+1))) : Prop :=
  letI := (μ.ring limitSpace).gradedRing
  ∃ a : H ℤ limitSpace (2*(i+1)),
    (DirectSum.of _ 2 x)^(i+1) = DirectSum.of _ (2*(i+1)) a ∧
    P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
      (ordinaryComplex ℤ ℤ limitSpace) (2*(i+1) : ℕ) a b = 1

def Positive (x : H ℤ limitSpace 2) : Prop :=
  ∃ g, LineSpaces.fundamental g ∧ LineSpaces.eval (ComplexProjectiveSpec.restrict 1 2 x) g = 1

def projective : Prop :=
  ∃ x, Positive x ∧ ∀ μ i, ∃! b, Dual μ x i b

/-- Exponent i counts factors b_(i+1). The other rank slots carry b₀. -/
abbrev Exp := ℕ →₀ ℕ
def weight (m : Exp) := m.sum fun i a => (i+1)*a
def length (m : Exp) := m.sum fun _ a => a
abbrev Mono (r k : ℕ) := {m : Exp // weight m = k ∧ length m ≤ r}
abbrev deg (r k : ℕ) := 2*(r+k)

variable (A : Utower) (R : ThomRingSpec.Ring A)
abbrev T (r : ℕ) := (A.level r).space
abbrev B (r k : ℕ) := HZ (T A r) (deg r k)
abbrev Tables := ∀ r k, 0 < r → Module.Basis (Mono r k) ℤ (B A r k)

/-- Lift the shuffle cross product along the identity from the compactly
generated product before applying the block multiplication. -/
def Product (r s k l : ℕ) (x : B A r k) (y : B A s l) (z : B A (r+s) (k+l)) : Prop :=
  let n := deg r k + deg s l
  let f := homologyFunctor ℤ ℤ (n : ℤ)
  let j := (SmashSpec.forgetK (A.level r) (A.level s)).map
  let m : (Spaces.product (A.level r) (A.level s)).space ⟶ T A (r+s) :=
    @TopCat.ofHom (Spaces.product (A.level r) (A.level s)).space (T A (r+s)) _ _ ⟨fun p => R.mul r s p.1 p.2, R.cont r s⟩
  IsIso (f.map j) ∧ ∃ u : f.obj (Spaces.product (A.level r) (A.level s)).space,
    f.map j u = JointGeometry.Homology.Specs.homologyCross ℤ (T A r) (T A s)
      (deg r k) (deg s l) (x ⊗ₜ[ℤ] y) ∧ HEq (f.map m u) z

def blocks (b : Tables A) : Prop :=
  ∀ r s k l hr hs (a : Mono r k) (d : Mono s l),
    ∃ t : Mono (r+s) (k+l), t.val = a.val + d.val ∧
      Product A R r s k l (b r k hr a) (b s l hs d)
        (b (r+s) (k+l) (Nat.add_pos_left hr s) t)

def generators (c : RankOneSpec.Coordinate A R) (x : H ℤ limitSpace 2)
    (b : Tables A) : Prop :=
  ∀ μ i, ∃ y, Dual μ x i y ∧ ∃ t : Mono 1 i,
    t.val = (match i with | 0 => 0 | j+1 => Finsupp.single j 1) ∧
    HEq (((homologyFunctor ℤ ℤ (2*(i+1) : ℕ)).map
      (TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(RankOneSpec.P,A.level 1)))) y) (b 1 i (by decide) t)

/-- The matrix from the product basis to the actual relative cell group
is invertible over ℤ, via lifts to the skeleton. -/
def layers (r : ℕ) (hr : 0 < r) (b : Tables A) : Prop :=
  ∃ w : CWStructure (A.level r), letI := w
    (∀ i, IsEmpty (Cell (A.level r) (2*i+1))) ∧
    ∀ k, let n := deg r k
         let X := ↥(A.level r)
         let j : skeletalSpace X (n+1) ⟶ T A r := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
         let p := homologyMap (projection (ordinaryFunctor ℤ ℤ) (skeletalPair X n)) (n : ℤ)
         ∃ lift : Mono r k → HZ (skeletalSpace X (n+1)) n,
           (∀ a, (homologyFunctor ℤ ℤ (n : ℤ)).map j (lift a) = b r k hr a) ∧
           ∃ e : (Mono r k →₀ ℤ) ≃ₗ[ℤ] chainGroup X ℤ ℤ n,
             ∀ a, e (Finsupp.single a 1) = p (lift a)

abbrev Word (k : ℕ) := {m : Exp // weight m = k}

/-- In the cofinal range r ≥ k the homogeneous polynomial modules
identify with level homology. Multiplying by the empty word of rank
one (the positive fiber class) leaves the word unchanged. -/
def stable : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A) (b : Tables A), blocks A R b →
    ∃ e : ∀ r k, 0 < r → k ≤ r → (Word k →₀ ℤ) ≃ₗ[ℤ] B A r k,
      (∀ r k hr hk (m : Word k), ∃ t : Mono r k,
        t.val = m.val ∧ e r k hr hk (Finsupp.single m 1) = b r k hr t) ∧
      ∀ r s k l hr hs hk hl (m : Word k) (n : Word l),
        ∃ w : Word (k+l), w.val = m.val + n.val ∧
          Product A R r s k l (e r k hr hk (Finsupp.single m 1))
            (e s l hs hl (Finsupp.single n 1))
            (e (r+s) (k+l) (Nat.add_pos_left hr s) (Nat.add_le_add hk hl) (Finsupp.single w 1))

def calculation : Prop :=
  ThomRingSpec.complex ∧ RankOneSpec.comparison ∧
  ∃ x, Positive x ∧ ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ c : RankOneSpec.Coordinate A R, ∃ b : Tables A,
      generators A R c x b ∧ blocks A R b ∧
      ∀ r, 0 < r → (∀ i, Subsingleton (HZ (T A r) (2*i+1))) ∧
        (∀ i, 0 < i → i < r → Subsingleton (HZ (T A r) (2*i))) ∧
        ∀ hr, layers A r hr b

open scoped OnePoint unitInterval

abbrev Sphere := compactify (Frames.Std ℂ 1)
abbrev Plane := TopCat.of LineSpaces.CP
abbrev StructureMaps := ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))

/-- Identify the positive projective two-cell with the unit fiber, including
its class in the normalized table. -/
def fiberClass (c : RankOneSpec.Coordinate A R) (b : Tables A)
    (e : LineSpaces.CP ≃ₜ Sphere) (g : HZ Plane 2) : Prop :=
  LineSpaces.fundamental g ∧
  (∀ v : Frames.Std ℂ 1, (LineSpaces.incl ℂ (e.symm (OnePoint.some v))).space =
    RankOneSpec.affine (v 0)) ∧
  (∀ p, c.h (LineSpaces.incl ℂ p) = R.η 1 (e p)) ∧
  ∃ t : Mono 1 0, t.val = 0 ∧
    (homologyFunctor ℤ ℤ 2).map (TopCat.ofHom ((R.η 1).hom.comp
      (⟨e,e.continuous⟩ : C(LineSpaces.CP,Sphere)))) g = b 1 0 (by decide) t

/-- Collapse CP¹ × X to Σ²X in the real-then-imaginary chart. -/
def quotientChart (e : LineSpaces.CP ≃ₜ Sphere) (X : BasedSpace.{0})
    (q : C(LineSpaces.CP × X, suspension (suspension X))) : Prop :=
  (∀ y, q (e.symm ∞, y) = (suspension (suspension X)).point) ∧
  (∀ p, q (p, X.point) = (suspension (suspension X)).point) ∧
  ∀ (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ y,
    q (e.symm (OnePoint.some (fun _ => ⟨chart t, chart u⟩)), y) =
      suspMk _ t (suspMk X u y)

/-- Cross with the oriented sphere, collapse, then apply the spectrum map.
The comparison holds on arbitrary classes, including before the stable range. -/
def transition (d : StructureMaps A) (e : LineSpaces.CP ≃ₜ Sphere) (g : HZ Plane 2)
    (r k : ℕ) (f : B A r k →ₗ[ℤ] B A (r+1) k) : Prop :=
  ∃ q : C(LineSpaces.CP × A.level r, suspension (suspension (A.level r))),
    quotientChart e (A.level r) q ∧ ∀ y : B A r k,
      let F := homologyFunctor ℤ ℤ ((2 + deg r k : ℕ) : ℤ)
      let u := JointGeometry.Homology.Specs.homologyCross ℤ Plane (T A r)
        2 (deg r k) (g ⊗ₜ[ℤ] y)
      HEq (F.map (TopCat.ofHom (d r).hom) (F.map (TopCat.ofHom q) u)) (f y)

/-- The maps into homogeneous polynomials form a compatible cocone and
are isomorphisms on a cofinal tail. The basis formula includes the rank-one
dual images, even for weights larger than one. Products add exponents. -/
def presentation (b : Tables A) (d : StructureMaps A)
    (e : LineSpaces.CP ≃ₜ Sphere) (g : HZ Plane 2) : Prop :=
  ∃ ι : ∀ r k, 0 < r → B A r k →ₗ[ℤ] (Word k →₀ ℤ),
    (∀ r k hr (a : Mono r k),
      ι r k hr (b r k hr a) = Finsupp.single ⟨a.val,a.property.1⟩ 1) ∧
    (∀ r k hr, k ≤ r → Function.Bijective (ι r k hr)) ∧
    (∀ r k hr, ∃ f : B A r k →ₗ[ℤ] B A (r+1) k,
      transition A d e g r k f ∧
      (∀ a : Mono r k, ∃ t : Mono (r+1) k, t.val = a.val ∧
        f (b r k hr a) = b (r+1) k (Nat.succ_pos r) t) ∧
      ∀ y, ι (r+1) k (Nat.succ_pos r) (f y) = ι r k hr y) ∧
    ∀ r s k l hr hs (a : Mono r k) (v : Mono s l),
      ∃ (w : Word (k+l)) (z : B A (r+s) (k+l)), w.val = a.val + v.val ∧
        Product A R r s k l (b r k hr a) (b s l hs v) z ∧
        ι (r+s) (k+l) (Nat.add_pos_left hr s) z = Finsupp.single w 1

/-- Apply to the very same normalized tables and structure maps as in
calculation and ThomRingSpec.complex. -/
def spectrum : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (c : RankOneSpec.Coordinate A R) x (b : Tables A), Positive x →
      generators A R c x b → blocks A R b →
      ∀ d : StructureMaps A, RankOneSpec.Stage A R d →
        ∃ e g, fiberClass A R c b e g ∧ presentation A R b d e g

end IndexGeometry.TOP05.ThomHomologySpec
