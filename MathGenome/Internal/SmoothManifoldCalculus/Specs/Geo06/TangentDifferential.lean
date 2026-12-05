import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

/-! The fiber differential of GEO-06 C02.03, on the shared germ tangent spaces. -/

namespace Specs.Geo06.TangentDifferential

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
open Filter Set
open scoped Topology

universe u

def differentialType :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N), IsSmoothMap S T f →
    ∀ p : M, TangentSpace S p →ₗ[ℝ] TangentSpace T (f p)

def differentialValue : differentialType.{u} := @_root_.SmoothManifolds.differential.{u}

def differential_specType :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f) (p : M),
    IsDifferential S T f p (differentialValue S T f hf p)

/-- Every representative of every smooth target germ pulls back to a smooth source
germ. Its evaluation by a tangent derivation is the defining action of the differential. -/
def differential_germ_formulaType :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f) (p : M)
    (h : SmoothGerm T (f p)) (r : N → ℝ), Germ.ofFun r = h.val →
    ∃ k : SmoothGerm S p, Germ.ofFun (r ∘ f) = k.val ∧
      ∀ v : TangentSpace S p, (differentialValue S T f hf p v).val h = v.val k

abbrev differential_existsType :=
  Specs.SmoothManifolds.Tangent.Differential.differential_existsType.{u}
abbrev differential_idType :=
  Specs.SmoothManifolds.Tangent.Differential.differential_idType.{u}
abbrev differential_compType :=
  Specs.SmoothManifolds.Tangent.Differential.differential_compType.{u}
abbrev differential_jacobianType :=
  Specs.SmoothManifolds.Tangent.Differential.differential_jacobianType.{u}
abbrev differential_curveType :=
  Specs.SmoothManifolds.Tangent.Differential.differential_curveType.{u}
abbrev differential_diffeomorphType :=
  Specs.SmoothManifolds.Tangent.Differential.differential_diffeomorphType.{u}

def differential_id_eqType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : M),
    ∃ hf : IsSmoothMap S S id, differentialValue S S id hf p = LinearMap.id

def differential_comp_eqType :=
  ∀ {n m l : ℕ} {a b c : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (U : SmoothManifold l c Q)
    (f : M → N) (g : N → Q)
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g)
    (p : M), ∃ hgf : IsSmoothMap S U (g ∘ f),
      differentialValue S U (g ∘ f) hgf p =
        (differentialValue T U g hg (f p)).comp (differentialValue S T f hf p)

/-- In any two compatible charts, including the original charts of a mixed atlas,
the coordinate map has an ambient extension and each such extension has the same
Jacobian, given by the intrinsic differential in those coordinates. -/
def differential_jacobian_of_compatible_chartsType :=
  ∀ {n m : ℕ} {a b a' b' : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f) (p : M)
    (e : ModelChart n a' M) (d : ModelChart m b' N),
    Specs.Geo06.TangentDerivations.CompatibleChartAt S p e →
    Specs.Geo06.TangentDerivations.CompatibleChartAt T (f p) d →
    ChartContDiffAt (⊤ : ℕ∞) e d f p ∧
    ∃ (xs : Fin n → SmoothGerm S p) (ys : Fin m → SmoothGerm T (f p))
      (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
      (F : TangentSpace T (f p) ≃ₗ[ℝ] Euclidean m),
      (∀ i, (xs i).val = Germ.ofFun (fun q => (e q).val i)) ∧
      (∀ j, (ys j).val = Germ.ofFun (fun q => (d q).val j)) ∧
      (∀ v i, E v i = v.val (xs i)) ∧
      (∀ w j, F w j = w.val (ys j)) ∧
      ∀ (V : Set (Euclidean n)) (H : Euclidean n → Euclidean m),
        IsOpen V → (e p).val ∈ V → ContDiffOn ℝ (⊤ : ℕ∞) H V →
        (fun q => H (e q).val) =ᶠ[𝓝 p] (fun q => (d (f q)).val) →
        ∀ v, F (differentialValue S T f hf p v) = fderiv ℝ H (e p).val (E v)

end Specs.Geo06.TangentDifferential
