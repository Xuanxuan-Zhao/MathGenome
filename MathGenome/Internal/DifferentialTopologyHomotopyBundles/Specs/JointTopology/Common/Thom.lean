import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSystems
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.ThomClass

noncomputable section
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
  P202Specs.CohomologyPairs
open scoped ChangeOfRings
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JointTopology.ThomSpec
open LocalSystems
universe u v w
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)

def punctured : Pair.{w} := ⟨TopCat.of V.Total, {z | z.2 ≠ 0}⟩

def fiberPair (x : X) : Pair.{w} :=
  ⟨TopCat.of (ULift.{w} (V.E x)), {z | z.down ≠ 0}⟩

def fiberIn (x : X) : fiberPair V x ⟶ punctured V where
  map := TopCat.ofHom ⟨fun z => ⟨x, z.down⟩,
    (FiberBundle.continuous_totalSpaceMk V.F V.E x).comp continuous_uliftDown⟩
  mapsTo := fun _ h => h

variable (g : V.Metric)

def disk : Set V.Total := {z | g.inner z.1 z.2 z.2 ≤ 1}
def diskPair : Pair.{w} :=
  ⟨TopCat.of (disk V g), {z | g.inner z.val.1 z.val.2 z.val.2 = 1}⟩

lemma sphere_ne (x : X) (v : V.E x) (h : g.inner x v v = 1) : v ≠ 0 := by
  rintro rfl
  have a := g.smul x 0 0 0
  simp [h] at a

def diskIn : diskPair V g ⟶ punctured V where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := fun z h => sphere_ne V g z.val.1 z.val.2 h

def fiberDisk (x : X) : Pair.{w} :=
  ⟨TopCat.of {z : ULift.{w} (V.E x) // g.inner x z.down z.down ≤ 1},
    {z | g.inner x z.val.down z.val.down = 1}⟩

def compareFiber (x : X) : fiberDisk V g x ⟶ fiberPair V x where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := fun z h => sphere_ne V g x z.val.down h

def diskFiberIn (x : X) : fiberDisk V g x ⟶ diskPair V g where
  map := TopCat.ofHom ⟨fun z => ⟨⟨x,z.val.down⟩, z.property⟩,
    ((fiberIn V x).map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  mapsTo := fun _ h => h

variable (R : Type u) [CommRing R]

def forget (P : Pair.{w}) (q : ℤ) :
    relativeCohomology R R P q ⟶ ordinaryCohomology R R P.space q :=
  HomologicalComplex.homologyMap (relativeToAbsolute R R P) q

def positiveTest {P Q : Pair.{w}} (n : ℕ) (i : P ⟶ Q)
    (a : relativeHomology R R P n) (c : relativeCohomology R R Q n) : Prop :=
  Function.Bijective (fun r : R => r • a) ∧
    Chains.relativePairing_value R R P n
      ((relativeCohomologyFunctor R R n).map i.op c) a = 1

/-- The family a supplies the selected positive generators, including in degree zero. -/
def oriented (a : ∀ x, relativeHomology R R (fiberPair V x) V.rank)
    (c : relativeCohomology R R (punctured V) V.rank) : Prop :=
  ∀ x, positiveTest R V.rank (fiberIn V x) (a x) c

def orientedDisk (a : ∀ x, relativeHomology R R (fiberPair V x) V.rank)
    (c : relativeCohomology R R (diskPair V g) V.rank) : Prop :=
  ∀ x, ∃ b : relativeHomology R R (fiberDisk V g x) V.rank,
    (relativeHomologyFunctor R R V.rank).map (compareFiber V g x) b = a x ∧
    positiveTest R V.rank (diskFiberIn V g x) b c

section LocalClasses
variable (P : Pair.{w}) (L : System.{u,v} R P.space)

def boundaries : (n : ℕ) → Submodule R (RelativeCochain P L n)
  | 0 => ⊥
  | n+1 => LinearMap.range (relativeCoboundary P L n)

def cycles (n : ℕ) : Submodule R (RelativeCochain P L n) := LinearMap.ker (relativeCoboundary P L n)

abbrev modSub {M : Type v} [AddCommGroup M] [Module R M] (Z B : Submodule R M) := ↥Z ⧸ B.comap Z.subtype

abbrev localH (n : ℕ) :=
  modSub R (cycles R P L n) (boundaries R P L n)

end LocalClasses

abbrev orientationFiber (x : X) := relativeHomology ℤ ℤ (fiberPair V x) V.rank

def projection : (punctured V).space ⟶ TopCat.of X :=
  TopCat.ofHom ⟨V.proj, FiberBundle.continuous_proj V.F V.E⟩

variable (O : System.{0,v} ℤ X)
abbrev twist := pullback (projection V) (over R (X := TopCat.of X) O)

-- Read a local cocycle on the included fiber as an ordinary integral
-- cochain with values in the (constant along that fiber) coefficient module.
def evaluates {P Q : Pair.{w}} (n : ℕ) (L : System.{u,v} R Q.space)
    (i : P ⟶ Q) (M : ModuleCat.{v} R)
    (e : ∀ s : Simplex P.space n, Fiber L (Top03Specs.LocalSingular.postcompose i.map s) = M)
    (c : localH R Q L n) (value : relativeHomology ℤ ℤ P n → M) : Prop :=
  let K := relativeCochains ℤ M P
  ∃ (a : cycles R Q L n) (b : (K.sc (n : ℤ)).g.hom.ker),
    Submodule.Quotient.mk a = c ∧
    (∀ s : Simplex P.space n,
      quotientCochainsEquiv ℤ M P n b.val (Submodule.Quotient.mk (Finsupp.single s 1)) =
        (e s ▸ a.val.val (Top03Specs.LocalSingular.postcompose i.map s) : M)) ∧
    ∀ z, Chains.relativePairing_value ℤ M P n
      ((cohomologyQuotientEquiv ℤ K n).symm (Submodule.Quotient.mk b)) z = value z

def twisted (ident : ∀ x, orientationFiber V x ≃ₗ[ℤ] O.obj ⟨x⟩)
    (c : localH R (punctured V) (twist V R O) V.rank) : Prop :=
  ∀ x, evaluates R V.rank (twist V R O) (fiberIn V x)
    ((over R (X := TopCat.of X) O).obj ⟨x⟩) (fun _ => rfl) c
    (fun z => (1 : R) ⊗ₜ[ℤ,Int.castRingHom R] (ident x z))

def twistedDisk (ident : ∀ x, orientationFiber V x ≃ₗ[ℤ] O.obj ⟨x⟩)
    (c : localH R (diskPair V g) (pullback (diskIn V g).map (twist V R O)) V.rank) : Prop :=
  ∀ x, evaluates R V.rank (pullback (diskIn V g).map (twist V R O)) (diskFiberIn V g x)
    ((over R (X := TopCat.of X) O).obj ⟨x⟩) (fun _ => rfl) c
    (fun z => (1 : R) ⊗ₜ[ℤ,Int.castRingHom R]
      (ident x ((relativeHomologyFunctor ℤ ℤ V.rank).map (compareFiber V g x) z)))

section Embedded
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
  SmoothManifolds.AbstractTubularData
attribute [local instance] normalTopology
variable {m n : ℕ} {A Y : Type w} [TopologicalSpace A] [TopologicalSpace Y]
  {T : SmoothManifold m .euclidean A} {S : SmoothManifold n .euclidean Y}
  {i : A → Y} (N : NormalBundle T S i) (K : TubularNeighborhood N)
  (a p : A) (hp : p ∈ (normalBundle N).baseSet a) (ρ : ℝ)

abbrev ambient (i : A → Y) := P202Specs.ThomClass.ambientPair i

open P202Specs.ThomClass in
def normalDisk : Set (P202Specs.ThomClass.Fiber N p) :=
  {z | ‖(fiberChart N a p hp z).down‖ ≤ ρ}

def normalPair : Pair.{w} :=
  ⟨TopCat.of (normalDisk N a p hp ρ),
    {z | z.val ≠ P202Specs.ThomClass.fiberOrigin N p}⟩

def normalIn (h : ∀ z ∈ normalDisk N a p hp ρ, z.val ∈ K.domain) :
    normalPair N a p hp ρ ⟶ P202Specs.ThomClass.slicePair N K p where
  map := TopCat.ofHom ⟨fun z => ⟨z.val.val, z.val.property, h _ z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  mapsTo := fun _ hz he => hz (Subtype.ext he)

open P202Specs.ThomClass in
def embedded {d : ℕ} (o : Orientation R N d)
    (c : relativeCohomology R R (ambient i) d) : Prop :=
  ∀ K : TubularNeighborhood N, NormalCompatible N K →
    ∀ (a p : A) (hp : p ∈ (normalBundle N).baseSet a) (ρ : ℝ), 0 < ρ →
      ∀ h : ∀ z ∈ normalDisk N a p hp ρ, z.val ∈ K.domain,
        let j := normalIn N K a p hp ρ h
        (relativeCohomologyFunctor R R d).map (j ≫ sliceToAmbient N K p).op c =
          (relativeCohomologyFunctor R R d).map (j ≫ sliceToFiber N K p).op (o.generator p)

/-- Signed point test for codimension zero. The complement already
has value zero because the cocycle is relative. -/
def signedPoints (i : A → Y) (sign : A → ℤˣ)
    (c : relativeCohomology R R (ambient i) 0) : Prop :=
  let C := relativeCochains R R (ambient i)
  ∃ b : (C.sc 0).g.hom.ker,
    Submodule.Quotient.mk b = cohomologyQuotientEquiv R C 0 c ∧
    ∀ p, quotientCochainsEquiv R R (ambient i) 0 b.val
      (Submodule.Quotient.mk (Finsupp.single
        ((simplexEquiv (TopCat.of Y) 0).symm (ContinuousMap.const _ (i p))) 1)) =
          ((sign p : ℤ) : R)
end Embedded

section ForgetLocal
variable (P : Pair.{w}) (L : System.{u,v} R P.space)

abbrev absolutePair : Pair.{w} := ⟨P.space, ∅⟩

def dropSupport (n : ℕ) :
    RelativeCochain P L n →ₗ[R] RelativeCochain (absolutePair P) L n :=
  Submodule.inclusion (by
    intro c _ s hs
    exact (hs (Top03Specs.LocalSingular.initial _)).elim)

def dropCycles (n : ℕ) :
    cycles R P L n →ₗ[R] cycles R (absolutePair P) L n :=
  (dropSupport R P L n).restrict (by
    intro c hc
    apply LinearMap.mem_ker.mpr
    exact congrArg (dropSupport R P L (n+1)) (LinearMap.mem_ker.mp hc))

def forgetLocal (n : ℕ) :
    localH R P L n →ₗ[R] localH R (absolutePair P) L n :=
  Submodule.mapQ _ _ (dropCycles R P L n) (by
    intro c hc
    change c.val ∈ boundaries R P L n at hc
    change dropSupport R P L n c.val ∈ boundaries R (absolutePair P) L n
    cases n with
    | zero =>
      change c.val = 0 at hc
      rw [hc, map_zero]
      exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨b, hb⟩ := hc
      exact ⟨dropSupport R P L k b, congrArg (dropSupport R P L (k+1)) hb⟩)
end ForgetLocal
set_option linter.checkUnivs false
private abbrev typeOf {α : Sort _} (_ : α) := α
abbrev puncturedType := typeOf (@punctured.{w})
abbrev fiberPairType := typeOf (@fiberPair.{w})
abbrev fiberInType := typeOf (@fiberIn.{w})
abbrev diskType := typeOf (@disk.{w})
abbrev diskPairType := typeOf (@diskPair.{w})
abbrev diskInType := typeOf (@diskIn.{w})
abbrev fiberDiskType := typeOf (@fiberDisk.{w})
abbrev compareFiberType := typeOf (@compareFiber.{w})
abbrev diskFiberInType := typeOf (@diskFiberIn.{w})
abbrev forgetType := typeOf (@forget.{u,w})
abbrev positiveTestType := typeOf (@positiveTest.{u,w})
abbrev orientedType := typeOf (@oriented.{u,w})
abbrev orientedDiskType := typeOf (@orientedDisk.{u,w})
abbrev boundariesType := typeOf (@boundaries.{u,v,w})
abbrev cyclesType := typeOf (@cycles.{u,v,w})
abbrev modSubType := typeOf (@modSub.{u,v})
abbrev localHType := typeOf (@localH.{u,v,w})
abbrev orientationFiberType := typeOf (@orientationFiber.{w})
abbrev projectionType := typeOf (@projection.{w})
abbrev twistType := typeOf (@twist.{u,v,w})
abbrev evaluatesType := typeOf (@evaluates.{u,v,w})
abbrev twistedType := typeOf (@twisted.{u,v,w})
abbrev twistedDiskType := typeOf (@twistedDisk.{u,v,w})
abbrev ambientType := typeOf (@ambient.{w})
abbrev normalDiskType := typeOf (@normalDisk.{w})
abbrev normalPairType := typeOf (@normalPair.{w})
abbrev normalInType := typeOf (@normalIn.{w})
abbrev embeddedType := typeOf (@embedded.{u,w})
abbrev signedPointsType := typeOf (@signedPoints.{u,w})
abbrev absolutePairType := typeOf (@absolutePair.{w})
abbrev dropSupportType := typeOf (@dropSupport.{u,v,w})
abbrev dropCyclesType := typeOf (@dropCycles.{u,v,w})
abbrev forgetLocalType := typeOf (@forgetLocal.{u,v,w})
abbrev puncturedValue : puncturedType.{w} := @punctured.{w}
abbrev fiberPairValue : fiberPairType.{w} := @fiberPair.{w}
abbrev fiberInValue : fiberInType.{w} := @fiberIn.{w}
abbrev diskValue : diskType.{w} := @disk.{w}
abbrev diskPairValue : diskPairType.{w} := @diskPair.{w}
abbrev diskInValue : diskInType.{w} := @diskIn.{w}
abbrev fiberDiskValue : fiberDiskType.{w} := @fiberDisk.{w}
abbrev compareFiberValue : compareFiberType.{w} := @compareFiber.{w}
abbrev diskFiberInValue : diskFiberInType.{w} := @diskFiberIn.{w}
abbrev forgetValue : forgetType.{u,w} := @forget.{u,w}
abbrev positiveTestValue : positiveTestType.{u,w} := @positiveTest.{u,w}
abbrev orientedValue : orientedType.{u,w} := @oriented.{u,w}
abbrev orientedDiskValue : orientedDiskType.{u,w} := @orientedDisk.{u,w}
abbrev boundariesValue : boundariesType.{u,v,w} := @boundaries.{u,v,w}
abbrev cyclesValue : cyclesType.{u,v,w} := @cycles.{u,v,w}
abbrev modSubValue : modSubType.{u,v} := @modSub.{u,v}
abbrev localHValue : localHType.{u,v,w} := @localH.{u,v,w}
abbrev orientationFiberValue : orientationFiberType.{w} := @orientationFiber.{w}
abbrev projectionValue : projectionType.{w} := @projection.{w}
abbrev twistValue : twistType.{u,v,w} := @twist.{u,v,w}
abbrev evaluatesValue : evaluatesType.{u,v,w} := @evaluates.{u,v,w}
abbrev twistedValue : twistedType.{u,v,w} := @twisted.{u,v,w}
abbrev twistedDiskValue : twistedDiskType.{u,v,w} := @twistedDisk.{u,v,w}
abbrev ambientValue : ambientType.{w} := @ambient.{w}
abbrev normalDiskValue : normalDiskType.{w} := @normalDisk.{w}
abbrev normalPairValue : normalPairType.{w} := @normalPair.{w}
abbrev normalInValue : normalInType.{w} := @normalIn.{w}
abbrev embeddedValue : embeddedType.{u,w} := @embedded.{u,w}
abbrev signedPointsValue : signedPointsType.{u,w} := @signedPoints.{u,w}
abbrev absolutePairValue : absolutePairType.{w} := @absolutePair.{w}
abbrev dropSupportValue : dropSupportType.{u,v,w} := @dropSupport.{u,v,w}
abbrev dropCyclesValue : dropCyclesType.{u,v,w} := @dropCycles.{u,v,w}
abbrev forgetLocalValue : forgetLocalType.{u,v,w} := @forgetLocal.{u,v,w}
end JointTopology.ThomSpec
