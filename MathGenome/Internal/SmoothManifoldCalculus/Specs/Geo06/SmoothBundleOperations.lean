import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleGluing
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleOperations

/-! Contracts for the functorial constructions in C02.06(d). The shared operation
records specify the actual fibers, their smooth total spaces and their local
coordinates on the original covers or the induced covers. -/

set_option autoImplicit false

namespace Specs.Geo06.SmoothBundleOperations

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData

universe u v w z t

/-- The standard wedge basis indexed by increasing (k)-element subsets,
with one fixed relabeling by a finite ordinal. -/
noncomputable def exteriorIndex (r k : ℕ) : Set.powersetCard (Fin r) k ≃ Fin (r.choose k) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin])

noncomputable def exteriorModelCoordinates (r k : ℕ) :
    (⋀[ℝ]^k (Euclidean r)) ≃ₗ[ℝ] Euclidean (r.choose k) :=
  (((Pi.basisFun ℝ (Fin r)).exteriorPower k).reindex (exteriorIndex r k)).equivFun

/-- The pullback bundle on the fibers at (f(p)), including its smooth map to
the original total space. -/
def exists_pullbackType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_pullbackType.{u,v,w,t}

/-- The identity on the common fibers of the composite and iterated pullbacks
induces a smooth bundle isomorphism. -/
def pullback_compType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.pullback_compType.{u,v,w,z,t}

/-- The fiber dual with coordinates given by evaluation on the original frame. -/
def exists_dualType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_dualType.{u,v,w}

/-- The fiberwise direct sum with the two original blocks of coordinates. -/
def exists_directSumType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_directSumType.{u,v,w,z,t}

/-- The algebraic tensor product with the product coordinates on pure tensors. -/
def exists_tensorType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_tensorType.{u,v,w,z,t}

/-- The actual exterior powers with coordinates in the standard wedge basis,
so that the changes of coordinates are the minors of the original matrices. -/
def exists_exteriorType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (k : ℕ),
    ∃ V : ExteriorBundle B k, V.modelEquiv = exteriorModelCoordinates r k

/-- The canonical algebraic identification in degree zero is a smooth
trivialization. -/
def exterior_zeroType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exterior_zeroType.{u,v,w}

/-- In degrees greater than the rank all fibers vanish and the bundle is
smoothly trivial of rank zero. -/
def exterior_above_rankType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleOperations.exterior_above_rankType.{u,v,w}

end Specs.Geo06.SmoothBundleOperations
