import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GoodPairQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Contractible

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains P202Specs.RelativeCupProduct
open P202Specs.CupProduct (hPullback)
namespace IndexGeometry.TOP05.PowerLiftSpec
open SmashSpec
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
abbrev k := ZMod 2

/-- A free contractible parameter space and a based G-space. -/
structure Data where
  G : Type
  [group : Group G]
  [finite : Finite G]
  E : Type u
  [top : TopologicalSpace E]
  [haus : T2Space E]
  [contract : ContractibleSpace E]
  [ea : MulAction G E]
  [ec : ContinuousConstSMul G E]
  [free : IsCancelSMul G E]
  W : BasedSpace.{u}
  [wa : MulAction G W]
  [wc : ContinuousConstSMul G W]
  fixed : ∀ g : G, g • W.point = W.point

attribute [instance] Data.group Data.finite Data.top Data.haus Data.contract Data.ea Data.ec
  Data.free Data.wa Data.wc
variable (A : Data.{u})
abbrev Total := A.E × A.W
abbrev Orbit := Quotient (MulAction.orbitRel A.G (Total A))
abbrev π : Total A → Orbit A := Quotient.mk _
abbrev up : Pair := ⟨TopCat.of (Total A), {x | x.2 = A.W.point}⟩
/-- Reduced Borel construction in the relative model (section retained). -/
abbrev borel : Pair := ⟨TopCat.of (Orbit A), π A '' (up A).subspace⟩
def proj : up A ⟶ borel A :=
  ⟨TopCat.ofHom ⟨π A, continuous_quotient_mk'⟩, fun _ h => Set.mem_image_of_mem _ h⟩
def inc (e : A.E) : pt A.W ⟶ up A :=
  ⟨TopCat.ofHom ⟨fun x => (e,x), continuous_const.prodMk continuous_id⟩, fun _ h => h⟩
def fiber (e : A.E) := inc A e ≫ proj A
def act (g : A.G) : pt A.W ⟶ pt A.W :=
  ⟨TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩, by rintro _ rfl; exact A.fixed g⟩

abbrev H := HR k
abbrev pull {P Q : Pair.{u}} (f : P ⟶ Q) := relativePullback k f
def Bottom (d : ℕ) : Prop :=
  0 < d ∧ ∀ n : ℕ, n < d → Subsingleton (relativeHomology k k (pt A.W) n)
def Fixed (d : ℕ) (a : H (pt A.W) d) : Prop := ∀ g, pull (act A g) d a = a

def restriction : Prop :=
  ∀ (D : Data.{u}) (d : ℕ), Bottom D d → ∀ e : D.E,
    Function.Injective (pull (fiber D e) d) ∧
    ∀ a : H (pt D.W) d, Fixed D d a ↔ ∃ b, pull (fiber D e) d b = a

/-- Includes restriction to a subgroup with the same EG and changes of EG. -/
def natural : Prop :=
  ∀ (D B : Data.{u}) (φ : D.G →* B.G) (l : C(D.E,B.E)) (f : BasedMap D.W B.W),
    (∀ g x, l (g • x) = φ g • l x) → (∀ g x, f (g • x) = φ g • f x) →
    ∃ F : borel D ⟶ borel B,
      (∀ e x, F.map (π D (e,x)) = π B (l e,f x)) ∧
      ∀ d e b, pull (fiber D e) d (pull F d b) =
        pull (pointed f) d (pull (fiber B (l e)) d b)

open scoped TensorProduct
/-- Relative exterior pairing, computed on open models of the fat wedge.
The two maps out of T can use the same EG coordinate. -/
def pairing : Prop :=
  ∀ (X Y : Data.{u}) (x : X.E) (y : Y.E)
    (S T : TwoSubspaces.{u}) (hs : S.IsOpen) (ht : T.IsOpen) (i : S.Map T)
    (a : T.leftPair ⟶ borel X) (b : T.rightPair ⟶ borel Y)
    (f : S.leftPair ⟶ pt X.W) (g : S.rightPair ⟶ pt Y.W),
    i.leftMap ≫ a = f ≫ fiber X x → i.rightMap ≫ b = g ≫ fiber Y y →
    ∀ (p q : ℕ) (u : H (borel X) p) (v : H (borel Y) q),
    let μ := P202.RelativeCupProduct.cupProductOfComparison k P202.RelativeCupProduct.comparison
    pull i.unionMap (p+q) (μ.product T ht p q (pull a p u ⊗ₜ[k] pull b q v)) =
      μ.product S hs p q (pull f p (pull (fiber X x) p u) ⊗ₜ[k]
        pull g q (pull (fiber Y y) q v))

open Top03.Products.Expected (productSubspaces productPairMap fstPairMap sndPairMap)
open scoped unitInterval

/-- Attach a collar to the relative subspace, as in SmashSpec.thick. -/
abbrev collar (P : Pair.{u}) : Pair :=
  ⟨TopCat.of {z : I × P.space // z.1 = 0 ∨ z.2 ∈ P.subspace},
    {z | (1/2 : ℝ) < z.val.1.val}⟩

def retractCollar (P : Pair.{u}) : collar P ⟶ P :=
  ⟨TopCat.ofHom ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩,by
    intro z hz
    apply z.property.resolve_left
    intro h
    change (1/2 : ℝ) < z.val.1.val at hz
    rw [h] at hz
    norm_num at hz⟩

def collarMap {P Q : Pair.{u}} (f : P ⟶ Q) : collar P ⟶ collar Q :=
  ⟨TopCat.ofHom ⟨fun z => ⟨(z.val.1,f.map z.val.2),z.property.imp_right fun h => f.mapsTo h⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (f.map.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩,
    fun _ h => h⟩

abbrev wedgePair (P Q : Pair.{u}) := productSubspaces (collar P) (collar Q)

lemma wedgeOpen (P Q : Pair.{u}) : (wedgePair P Q).IsOpen := by
  have op (R : Pair.{u}) : IsOpen (collar R).subspace :=
    isOpen_lt continuous_const
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  exact ⟨(op P).preimage continuous_fst,(op Q).preimage continuous_snd⟩

def exterior (P Q : Pair.{u}) (p q : ℕ) (a : H P p) (b : H Q q) :
    H (wedgePair P Q).unionPair (p+q) :=
  (P202.RelativeCupProduct.cupProductOfComparison k P202.RelativeCupProduct.comparison).product
    _ (wedgeOpen P Q) p q
    (pull (fstPairMap (collar P) (collar Q) ≫ retractCollar P) p a ⊗ₜ[k]
     pull (sndPairMap (collar P) (collar Q) ≫ retractCollar Q) q b)

/-- The Borel exterior pairing restricts to the actual reduced smash
pairing, transported through the fat wedge and compact generation. -/
def smashPairing : Prop :=
  ∀ (X Y : Data.{u}) (x : X.E) (y : Y.E),
    Nonempty (Spaces.basedCells X.W) → Nonempty (Spaces.basedCells Y.W) →
    ∀ (p q : ℕ) (a : H (borel X) p) (b : H (borel Y) q),
    ∃! z : H (pt (Spaces.smashProduct X.W Y.W)) (p+q),
      ∃ w : H (fat X.W Y.W) (p+q),
      pull (collapse X.W Y.W) (p+q) z = pull (forgetK X.W Y.W) (p+q) w ∧
      pull (downProd X.W Y.W) (p+q) w =
        exterior (pt X.W) (pt Y.W) p q (pull (fiber X x) p a) (pull (fiber Y y) q b) ∧
      pull (downProd X.W Y.W) (p+q) w =
        pull (productPairMap (collarMap (fiber X x)) (collarMap (fiber Y y))).unionMap
          (p+q) (exterior (borel X) (borel Y) p q a b)

open P202Specs.GoodPairQuotient (quotientPair quotientPairMap)

/-- Mapping cylinder of the inclusion, relative to its free end. -/
abbrev cylinder (P : Pair.{u}) : Pair :=
  ⟨(collar P).space, {z | z.val.1 = 1}⟩

def lower (P : Pair.{u}) : cylinder P ⟶ P :=
  ⟨(retractCollar P).map, fun z h => z.property.resolve_left (by
    change z.val.1 = 1 at h
    rw [h]
    norm_num)⟩

def cylinderMap {P Q : Pair.{u}} (f : P ⟶ Q) : cylinder P ⟶ cylinder Q :=
  ⟨(collarMap f).map,fun _ h => h⟩

/-- The homotopy cofiber of the section models the based homotopy orbits.
The comparison with relative classes uses the two canonical maps. -/
def cofiberComparison : Prop :=
  ∀ (P : Pair.{u}), P.subspace.Nonempty → ∀ n : ℕ,
    Function.Bijective (pull (lower P) n) ∧
    Function.Bijective (pull (quotientPairMap (cylinder P)) n)

def basedRestriction : Prop :=
  ∀ (D : Data.{u}) (d : ℕ), Bottom D d → ∀ e : D.E,
    let q := quotientPairMap (cylinder (borel D))
    let res := fun b => pull (cylinderMap (fiber D e)) d (pull q d b)
    Function.Injective res ∧
    ∀ a : H (pt D.W) d, Fixed D d a ↔ ∃ b, res b = pull (lower (pt D.W)) d a

/-- Use the compactly generated product before both quotient operations. -/
def KT : TopCat.{u} :=
  @TopCat.of (Total A) (TopologicalSpace.compactlyGenerated.{u} (Total A))
def KB : Pair.{u} :=
  ⟨@TopCat.of (Orbit A) (TopologicalSpace.coinduced (π A) (inferInstanceAs
    (TopologicalSpace (KT A)))), (borel A).subspace⟩
abbrev kpπ : KT A → (KB A).space := π A
abbrev red := quotientPair (KB A)
abbrev orbitSpace (e : A.E) : BasedSpace.{u} :=
  ⟨(red A).space,(quotientPairMap (KB A)).map (π A (e,A.W.point))⟩
abbrev tag (e : A.E) (x : A.W) : (red A).space :=
  (quotientPairMap (KB A)).map (π A (e,x))

open private continuous_from_kification_id continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
def forgetB : KB A ⟶ borel A :=
  ⟨TopCat.ofHom (X := (KB A).space) (Y := (borel A).space) ⟨id,by
    have h : Topology.IsQuotientMap (kpπ A) := ⟨⟨rfl⟩,Quotient.mk_surjective⟩
    exact h.continuous_iff.mpr ((proj A).map.hom.continuous.comp
      (@continuous_from_kification_id (Total A) instTopologicalSpaceProd))⟩,fun _ h => h⟩

def incl [UCompactlyGeneratedSpace.{u} A.W] (e : A.E) : BasedMap A.W (orbitSpace A e) := by
  have c : Continuous (Y := KT A) (fun x : A.W => (e,x)) := by
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro K g
    exact @continuous_to_kification (Total A) instTopologicalSpaceProd K
      ⟨fun x => (e,g x),continuous_const.prodMk g.continuous⟩
  have h : Topology.IsQuotientMap (kpπ A) := ⟨⟨rfl⟩,Quotient.mk_surjective⟩
  exact ⟨⟨tag A e,(quotientPairMap (KB A)).map.hom.continuous.comp (h.continuous.comp c)⟩,rfl⟩

structure Retraction (X : BasedSpace.{u}) where
  r : C(I × X,W X)
  fix : ∀ p : W X, r p.val = p

def Regular : Prop :=
  ∃ R : Retraction A.W, ∀ (g : A.G) t x,
    (R.r (t,g • x)).val = ((R.r (t,x)).val.1,g • (R.r (t,x)).val.2)

open SpaceBridge (smashPoint)
def smashRetraction : Prop :=
  (∀ X : BasedSpace.{u}, Nonempty (Spaces.basedCells X) → Nonempty (Retraction X)) ∧
  ∀ (X Y : BasedSpace.{u}) (R : Retraction X) (S : Retraction Y),
    ∃ T : Retraction (smash X Y), ∀ t x y,
      (T.r (t,smashPoint X Y x y)).val =
        (min t (max (R.r (t,x)).val.1 (S.r (t,y)).val.1),
         smashPoint X Y (R.r (t,x)).val.2 (S.r (t,y)).val.2)

abbrev sq (X : BasedSpace.{u}) := smash X X
def two (X : BasedSpace.{u}) (x : Fin 2 → X) := smashPoint X X (x 0) (x 1)
def four (X : BasedSpace.{u}) (x : Fin 4 → X) :=
  smashPoint (sq X) (sq X) (smashPoint X X (x 0) (x 1)) (smashPoint X X (x 2) (x 3))
def Permutes (D : Data.{u}) {n : ℕ} (X Y : BasedSpace.{u}) (p : (Fin n → X) → Y) : Prop :=
  ∃ e : Y ≃ₜ D.W, e Y.point = D.W.point ∧ ∀ g : D.G, ∃ perm : Equiv.Perm (Fin n),
    ∀ x, g • e (p x) = e (p (x ∘ perm))

def permutationRegular : Prop :=
  ∀ (D : Data.{u}) (X : BasedSpace.{u}), Nonempty (Retraction X) →
    Permutes D X (sq X) (two X) ∨ Permutes D X (sq (sq X)) (four X) → Regular D

def sectionComparison : Prop :=
  ∀ D : Data.{u}, Regular D → ∀ n,
    Function.Bijective (pull (forgetB D) n) ∧
    Function.Bijective (pull (quotientPairMap (KB D)) n) ∧
    ∀ e : D.E, Nonempty (Retraction (orbitSpace D e))

def orbitRestriction : Prop :=
  ∀ (D : Data.{u}) [UCompactlyGeneratedSpace.{u} D.W], Regular D →
    ∀ d, Bottom D d → ∀ e : D.E,
    Function.Injective (pull (pointed (incl D e)) d) ∧
    ∀ a, Fixed D d a ↔ ∃ b, pull (pointed (incl D e)) d b = a

def orbitNatural : Prop :=
  ∀ (D B : Data.{u}) [UCompactlyGeneratedSpace.{u} D.W] [UCompactlyGeneratedSpace.{u} B.W]
    (φ : D.G →* B.G) (l : C(D.E,B.E)) (f : BasedMap D.W B.W),
    (∀ g x, l (g • x) = φ g • l x) → (∀ g x, f (g • x) = φ g • f x) →
    ∀ e : D.E, ∃ F : BasedMap (orbitSpace D e) (orbitSpace B (l e)),
      (∀ t x, F (tag D t x) = tag B (l t) (f x)) ∧
      ∀ d b, pull (pointed (incl D e)) d (pull (pointed F) d b) =
        pull (pointed f) d (pull (pointed (incl B (l e))) d b)

def ProductClass (X Y : BasedSpace.{u}) (p q : ℕ) (a : H (pt X) p) (b : H (pt Y) q)
    (z : H (pt (smash X Y)) (p+q)) : Prop :=
  ∃ w, pull (collapse X Y) (p+q) z = pull (forgetK X Y) (p+q) w ∧
    pull (downProd X Y) (p+q) w = exterior (pt X) (pt Y) p q a b

/-- The source can already be reordered, or f can rearrange the four slots.
Both parameter maps may be the identity on the same EG. -/
def sharedProduct : Prop :=
  ∀ (D X Y : Data.{u}) [UCompactlyGeneratedSpace.{u} D.W]
    [UCompactlyGeneratedSpace.{u} X.W] [UCompactlyGeneratedSpace.{u} Y.W],
    Regular X → Regular Y →
    ∀ (φ : D.G →* X.G) (ψ : D.G →* Y.G) (l : C(D.E,X.E)) (m : C(D.E,Y.E))
      (f : BasedMap D.W (smash X.W Y.W)),
    (∀ g t, l (g • t) = φ g • l t) → (∀ g t, m (g • t) = ψ g • m t) →
    (∀ g w x y, f w = smashPoint X.W Y.W x y →
      f (g • w) = smashPoint X.W Y.W (φ g • x) (ψ g • y)) →
    ∀ e : D.E, ∃ F : BasedMap (orbitSpace D e)
      (smash (orbitSpace X (l e)) (orbitSpace Y (m e))),
    (∀ t w x y, f w = smashPoint X.W Y.W x y →
      F (tag D t w) = smashPoint _ _ (tag X (l t) x) (tag Y (m t) y)) ∧
    ∀ (p q : ℕ) (a : H (pt (orbitSpace X (l e))) p) (b : H (pt (orbitSpace Y (m e))) q),
      ∃! z, ProductClass _ _ p q a b z ∧
        ∃! v, ProductClass X.W Y.W p q (pull (pointed (incl X (l e))) p a)
          (pull (pointed (incl Y (m e))) q b) v ∧
          pull (pointed (incl D e)) (p+q) (pull (pointed F) (p+q) z) =
            pull (pointed f) (p+q) v

/-- Transposition of the two rows of smash factors, and the Cartan
reordering from rows to columns. -/
def Swaps (X : BasedSpace.{u}) (s : BasedMap (sq X) (sq X)) : Prop :=
  ∀ x y, s (smashPoint X X x y) = smashPoint X X y x

def rearrangement : Prop :=
  (∀ X : BasedSpace.{u}, ∃ s, Swaps X s) ∧
  ∀ X Y : BasedSpace.{u}, ∃ f : BasedMap (sq (smash X Y)) (smash (sq X) (sq Y)),
    (∀ x y a b, f (smashPoint _ _ (smashPoint X Y x y) (smashPoint X Y a b)) =
      smashPoint _ _ (smashPoint X X x a) (smashPoint Y Y y b)) ∧
    ∀ s u v, Swaps (smash X Y) s → Swaps X u → Swaps Y v →
    ∀ w x y, f w = smashPoint _ _ x y → f (s w) = smashPoint _ _ (u x) (v y)
end IndexGeometry.TOP05.PowerLiftSpec
