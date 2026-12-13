import MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.CohomologyExactSequence
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
namespace GeoVolumeTwo.EtaContinuous
open GaloisFormalization.GH.Model
universe u v w

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

def Coind := C(G,M)
instance : AddCommGroup (Coind G M) := inferInstanceAs (AddCommGroup C(G,M))
instance : TopologicalSpace (Coind G M) := ⊥
instance : DiscreteTopology (Coind G M) := ⟨rfl⟩
def ev (f : Coind G M) : C(G,M) := f
instance : DistribMulAction G (Coind G M) where
  smul g f := (ev G M f).comp ⟨fun x => x * g, continuous_id.mul continuous_const⟩
  one_smul f := ContinuousMap.ext fun x => congrArg (ev G M f) (mul_one x)
  mul_smul g h f := ContinuousMap.ext fun x => congrArg (ev G M f) (mul_assoc x g h).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

def orbit : M →+ Coind G M where
  toFun m := (⟨fun x => x • m, continuous_id.smul continuous_const⟩ : C(G,M))
  map_zero' := ContinuousMap.ext fun x => smul_zero x
  map_add' a b := ContinuousMap.ext fun x => smul_add x a b

def Effacement : Prop :=
  Function.Injective (orbit G M) ∧
  (∀ (g : G) (m : M), orbit G M (g • m) = g • orbit G M m) ∧
  ∃ _ : ContinuousSMul G (Coind G M), ∀ n : ℕ, Subsingleton (ContinuousH G (Coind G M) (n+1))

structure Coeff where
  obj : Type v
  [add : AddCommGroup obj]
  [top : TopologicalSpace obj]
  [disc : DiscreteTopology obj]
  [act : DistribMulAction G obj]
  [cont : ContinuousSMul G obj]
attribute [instance] Coeff.add Coeff.top Coeff.disc Coeff.act Coeff.cont

/-- Splitting characterization of injectivity. -/
def Inj (J : Coeff.{u,v} G) : Prop :=
  ∀ (B : Coeff.{u,max u v} G) (i : J.obj →+ B.obj),
    Function.Injective i → (∀ g : G, ∀ x, i (g • x) = g • i x) →
    ∃ r : B.obj →+ J.obj, (∀ g : G, ∀ y, r (g • y) = g • r y) ∧ ∀ x, r (i x) = x

/-- An injective resolution cut into short exact sequences at its cycles.
The resolved module is B 0, and d n is p n followed by i (n+1). -/
structure Resolution where
  B : ℕ → Coeff.{u,v} G
  J : ℕ → Coeff.{u,v} G
  seq : ∀ n, ShortExactCoefficients G (B n).obj (J n).obj (B (n+1)).obj
  inj : ∀ n, Inj G (J n)

variable {G}
def Resolution.fixedP (R : Resolution G) (n : ℕ) :
    fixedCoefficients G (R.J n).obj ⊤ →ₗ[ℤ] fixedCoefficients G (R.B (n+1)).obj ⊤ :=
  (((R.seq n).p.toIntLinearMap).comp (fixedCoefficients G (R.J n).obj ⊤).subtype).codRestrict _
    fun a => (mem_fixedCoefficients _ _ _ _).mpr fun g hg => by
      change g • (R.seq n).p a.val = (R.seq n).p a.val
      rw [← (R.seq n).p_equivariant, (mem_fixedCoefficients _ _ _ _).mp a.property g hg]

variable (G)
/-- H^(n+1) of the invariant resolution has cycles (B (n+1))^G and
boundaries p n ((J n)^G). -/
def DerivedComparison : Prop :=
  Nonempty (ContinuousH G M 0 ≃ₗ[ℤ] fixedCoefficients G M ⊤) ∧
  ∀ (R : Resolution.{u,v} G) (n : ℕ),
    Nonempty (ContinuousH G (R.B 0).obj (n+1) ≃ₗ[ℤ]
      (fixedCoefficients G (R.B (n+1)).obj ⊤ ⧸ LinearMap.range (R.fixedP n)))

def ExactRows : Prop :=
  ∀ (A B C : Coeff.{u,v} G) (S : ShortExactCoefficients G A.obj B.obj C.obj),
    (∀ n, Function.Injective (S.cochainI n) ∧ Function.Exact (S.cochainI n) (S.cochainP n) ∧
      Function.Surjective (S.cochainP n)) ∧ ∃ δ, S.IsLongExact δ

structure Layer where
  Q : Type u
  [grp : Group Q]
  [top : TopologicalSpace Q]
  [tg : IsTopologicalGroup Q]
  A : Coeff.{u,v} Q
  π : G →* Q
  cont : Continuous π
  surj : Function.Surjective π
  i : A.obj →+ M
  inj : Function.Injective i
  eqv : ∀ g : G, ∀ a, i (π g • a) = g • i a
attribute [instance] Layer.grp Layer.top Layer.tg

variable {G M}
namespace Layer
variable (L : Layer G M)
abbrev co (n : ℕ) := continuousCochainMap L.π L.cont L.i n
abbrev cy (n : ℕ) := continuousCocycleMap L.π L.cont L.i L.eqv n
abbrev H (n : ℕ) := continuousCohomologyMap L.π L.cont L.i L.eqv n
def restrict (D : Subgroup G) : Layer D M where
  Q := (L.π.comp D.subtype).range
  A := { obj := L.A.obj }
  π := (L.π.comp D.subtype).rangeRestrict
  cont := (L.cont.comp continuous_subtype_val).subtype_mk _
  surj := MonoidHom.rangeRestrict_surjective _
  i := L.i
  inj := L.inj
  eqv g := L.eqv g.val
end Layer

/-- Representative criterion for a filtered colimit. Cochains embed compatibly,
every class lifts above every starting index, and equality is witnessed by
equality of the lifted classes at a common refinement. -/
def Comparison {ι : Type w} (L : ι → Layer G M) (refines : ι → ι → Prop) : Prop :=
  ∀ n : ℕ,
    (∀ i, Function.Injective ((L i).co n)) ∧
    (∀ i j, refines i j → LinearMap.range ((L i).co n) ≤ LinearMap.range ((L j).co n)) ∧
    (∀ i (c : continuousCochains G M n), ∃ j, refines i j ∧ c ∈ LinearMap.range ((L j).co n)) ∧
    (∀ i (x : ContinuousH G M n), ∃ j, refines i j ∧ x ∈ LinearMap.range ((L j).H n)) ∧
    ∀ i (a b : continuousCocycles G M n),
      continuousClass G M n a = continuousClass G M n b ↔
        ∃ j, refines i j ∧ ∃ c d : continuousCocycles (L j).Q (L j).A.obj n,
          (L j).cy n c = a ∧ (L j).cy n d = b ∧
          continuousClass (L j).Q (L j).A.obj n c = continuousClass (L j).Q (L j).A.obj n d

variable (G M)
def finiteLayer (U : OpenNormalSubgroup G) : Layer G M where
  Q := G ⧸ U.toSubgroup
  A := { obj := fixedCoefficients G M U.toSubgroup }
  π := QuotientGroup.mk' U.toSubgroup
  cont := QuotientGroup.continuous_mk
  surj := QuotientGroup.mk'_surjective _
  i := (fixedCoefficients G M U.toSubgroup).subtype.toAddMonoidHom
  inj := Subtype.val_injective
  eqv := quotientFixedAction_mk G M _

def FiniteComparison : Prop :=
  (∀ U : OpenNormalSubgroup G, Finite (G ⧸ U.toSubgroup)) ∧
  Comparison (finiteLayer G M) (· ≥ ·) ∧
  ∀ (D : Subgroup G), IsClosed (D : Set G) →
    Comparison (fun U => (finiteLayer G M U).restrict D) (· ≥ ·) ∧
    ∀ (U : OpenNormalSubgroup G) (n : ℕ)
      (x : ContinuousH (G ⧸ U.toSubgroup) (fixedCoefficients G M U.toSubgroup) n),
      continuousRestriction G M D n (continuousInflation G M U.toSubgroup n x) =
        ((finiteLayer G M U).restrict D).H n
          (continuousRestriction _ (finiteLayer G M U).A.obj (((finiteLayer G M U).π.comp D.subtype).range) n x)

structure Part extends Coeff.{u,v} G where
  i : obj →+ M
  inj : Function.Injective i
  eqv : ∀ g : G, ∀ a, i (g • a) = g • i a

variable {G M}
def Part.layer (P : Part G M) : Layer G M where
  Q := G
  A := P.toCoeff
  π := MonoidHom.id G
  cont := continuous_id
  surj := Function.surjective_id
  i := P.i
  inj := P.inj
  eqv := P.eqv

variable (G M)
def UnionComparison : Prop :=
  ∀ {ι : Type w} [Nonempty ι] (P : ι → Part G M),
    Directed (· ≤ ·) (fun i => Set.range (P i).i) →
    (∀ m : M, ∃ i, m ∈ Set.range (P i).i) →
    Comparison (fun i => (P i).layer) (fun i j => Set.range (P i).i ⊆ Set.range (P j).i)
namespace Specs
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
def effacement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M], Effacement G M
def derivedComparison : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M], DerivedComparison G M
def exactRows : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], ExactRows.{u,v} G
def finiteComparison : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M], FiniteComparison G M
def unionComparison : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M], UnionComparison.{u,v,w} G M
def realization : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M],
    ∃ (R : Resolution.{u,max u v} G) (e : M ≃+ (R.B 0).obj),
      (∀ g : G, ∀ m, e (g • m) = g • e m) ∧ ∀ n : ℕ,
      Nonempty (ContinuousH G M (n+1) ≃ₗ[ℤ]
        (fixedCoefficients G (R.B (n+1)).obj ⊤ ⧸ LinearMap.range (R.fixedP n)))
end Specs
end GeoVolumeTwo.EtaContinuous
