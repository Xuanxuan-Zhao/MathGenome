import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.ThomLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_6
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
  P202Specs.SingularChains SmoothManifolds SmoothManifolds.AtlasData
  SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
open scoped TensorProduct
attribute [local instance] normalTopology
namespace JointTopology.NormalOrderSpec
open EmbeddingSpec BundleOrientationSpec BOrientationSpec ThomSpec ThomClassSpec
  LocalSystems
universe w
def orderType : Prop :=
  ∀ {X : Type w} [AddCommGroup X] [Module ℝ X] (r s : ℕ)
    (ν : ⋀[ℝ]^r X) (τ : ⋀[ℝ]^s X),
    (exteriorPower.wedge ℝ X s r τ (((-1 : ℤ)^(r*s)) • ν)).val =
      (exteriorPower.wedge ℝ X r s ν τ).val

def diagonalType : Prop :=
  ∀ {X : Type w} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (s : ℕ), Module.finrank ℝ X = s →
    ∃ L : X ≃ₗ[ℝ] X, (∀ v w, L (v-w) = w-v) ∧
      (LinearEquiv.det L).val = (-1 : ℝ)^s ∧ (-1 : ℤ)^(s*s) = (-1 : ℤ)^s

variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i)
  (R : Type) [CommRing R]
open P202Specs.ThomClass (ambientPair HasFiberValues)

def signType : Prop :=
  ∀ {m n d : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M] [CompactSpace P]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
    {i : P → M}, IsSmoothEmbedding T S i → ∀ (N : NormalBundle T S i),
    (∀ _ : P, d = n-m) → ∀ (R : Type) [CommRing R]
    (o : P202Specs.ThomClass.Orientation R N d)
    (c : relativeCohomology R R (ambientPair i) d), embedded R N o c →
    ∀ k : ℕ, ∃ t : P202Specs.ThomClass.Orientation R N d,
      (∀ x, t.generator x = ((-1 : ℤ)^k) • o.generator x) ∧
      ∀ b, embedded R N t b ↔ b = ((-1 : ℤ)^k) • c

/-- Compare representatives by evaluating on every singular simplex. -/
def represents (A : Pair.{w}) (r : ℕ) (f : Simplex A.space r → R)
    (c : relativeCohomology R R A r) : Prop :=
  let C := relativeCochains R R A
  ∃ b : (C.sc (r : ℤ)).g.hom.ker,
    Submodule.Quotient.mk b = cohomologyQuotientEquiv R C r c ∧
    ∀ s, quotientCochainsEquiv R R A r b.val (Submodule.Quotient.mk (Finsupp.single s 1)) = f s

def changes (A : Pair.{w}) (r : ℕ) (c : relativeCohomology ℤ ℤ A r)
    (b : relativeCohomology R R A r) : Prop :=
  ∃ f, represents ℤ A r f c ∧ represents R A r (fun s => (f s : R)) b

def rationalType : Prop :=
  ∀ {m n d : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M] [CompactSpace P]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
    {i : P → M}, IsSmoothEmbedding T S i → ∀ (N : NormalBundle T S i),
    (∀ _ : P, d = n-m) → ∀ (o : P202Specs.ThomClass.Orientation ℤ N d)
    (c : relativeCohomology ℤ ℤ (ambientPair i) d), embedded ℤ N o c →
    ∃ t : P202Specs.ThomClass.Orientation ℚ N d,
      (∀ x, changes ℚ _ d (o.generator x) (t.generator x)) ∧
      ∀ b, embedded ℚ N t b ↔ changes ℚ _ d c b

def zeroType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M] [CompactSpace P]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
    (i : C(P,M)), IsSmoothEmbedding T S i → n-m = 0 → ∀ (N : NormalBundle T S i)
    (R : Type) [CommRing R] (σ : P → ℤˣ)
    (a : Z (res i (constLine R M)) 0),
    (∀ s, a.val.val s = ((σ (Top03Specs.LocalSingular.vertex s 0)).val : R)) →
    ∃ d : cycles R (supportPair i) (constLine R M) 0,
      CupCapSpec.restrictAlong (TopCat.ofHom i) (A := constLine R M) d.val.val = a.val.val ∧
      ∃ (o : P202Specs.ThomClass.Orientation R N 0)
        (c : relativeCohomology R R (ambientPair i) 0),
        represents R _ 0 d.val.val c ∧ signedPoints R i σ c ∧ embedded R N o c

variable (D : Comparison.Presentation (normalBundle N)) (O : Orientation D.V)
abbrev unitSystem := input i (constLine R M) N D O

/-- A parallel unit in the orientation line. The integral generators need
only be chosen pointwise, allowing nonorientable bundles modulo two. -/
def unitValues (g : ∀ x, H D.V x) (a : Z (unitSystem i N R D O) 0) : Prop :=
  ∀ s, a.val.val s = (1 : R) ⊗ₜ[R] image D.V O R
    (Top03Specs.LocalSingular.vertex s 0) (g _)

/-- Read the oriented fiber cocycle on the lifted model, evaluating it on
integral chains by restriction of scalars. -/
def dual (x : P) (j : ThomSpec.fiberPair D.V x ⟶ P202Specs.ThomClass.fiberPair N x)
    (z : orientationFiber D.V x)
    (c : relativeCohomology R R (P202Specs.ThomClass.fiberPair N x) D.V.rank) : Prop :=
  let A := ThomSpec.fiberPair D.V x
  let r := D.V.rank
  let K := relativeCochains ℤ R A
  ∃ f, represents R A r f ((relativeCohomologyFunctor R R r).map j.op c) ∧
    ∃ b : (K.sc (r : ℤ)).g.hom.ker,
      (∀ s, quotientCochainsEquiv ℤ R A r b.val (Submodule.Quotient.mk (Finsupp.single s 1)) = f s) ∧
      Chains.relativePairing_value ℤ R A r
        ((cohomologyQuotientEquiv ℤ K r).symm (Submodule.Quotient.mk b)) z = 1

def unitsType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
    (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
    (O : Orientation D.V) (g : ∀ x, H D.V x),
    (LocalChoice D.V g → ∀ (R : Type) [CommRing R], ∃ a, unitValues i N R D O g a) ∧
    ((∀ x, P202Specs.LocalOrientation.IsGenerator ℤ (g x)) →
      ∃ a, unitValues i N (ZMod 2) D O g a)

def positiveType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M] [CompactSpace P]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
    (i : C(P,M)), IsSmoothEmbedding T S i → ∀ (N : NormalBundle T S i)
    (D : Comparison.Presentation (normalBundle N)), 0 < D.V.rank →
    ∀ (O : Orientation D.V) (R : Type) [CommRing R]
    (g : ∀ x, H D.V x), (∀ x, P202Specs.LocalOrientation.IsGenerator ℤ (g x)) →
    ∀ a, unitValues i N R D O g a →
    ∀ (e : Lift D.V), (∀ x, LiftCompatible D.V x (e x)) →
    ∀ (u : cycles ℤ (punctured D.V) (coeff D.V O) D.V.rank)
      (b : cycles R (punctured D.V) (twist D.V R O.system) D.V.rank),
    normalized D.V O e (Submodule.Quotient.mk u) → ThomIsoSpec.reduces D.V O R u b →
    let L := constLine R M
    let k := 0 + D.V.rank
    ∀ (E : localH R (punctured D.V) (output i L N D O) k ≃ₗ[R]
          localH R (supportPair i) L k),
    (∀ A : TubularNeighborhood N, P202Specs.ThomClass.NormalCompatible N A →
      ∃ j : (tubePair i N A).space ⟶ (punctured D.V).space,
        (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) ∧
        matching i L N D O A j k E) →
    ∀ d : cycles R (punctured D.V) (output i L N D O) k,
    d.val.val = ThomIsoSpec.right D.V O R (input i L N D O) 0 a.val.val b.val.val →
    ∃ o : P202Specs.ThomClass.Orientation R N D.V.rank,
      (∀ x, ∃ j : ThomSpec.fiberPair D.V x ⟶ P202Specs.ThomClass.fiberPair N x,
        (∀ z, (j.map z).val = ⟨x,(D.e x).symm z.down⟩) ∧ dual i N R D x j (e x (g x)) (o.generator x)) ∧
      ∀ c, embedded R N o c ↔
        ∃ y : cycles R (supportPair i) L D.V.rank,
          HEq (E (Submodule.Quotient.mk d)) (Submodule.Quotient.mk y : localH R (supportPair i) L D.V.rank) ∧
          represents R (ambientPair i) D.V.rank y.val.val c
end JointTopology.NormalOrderSpec
