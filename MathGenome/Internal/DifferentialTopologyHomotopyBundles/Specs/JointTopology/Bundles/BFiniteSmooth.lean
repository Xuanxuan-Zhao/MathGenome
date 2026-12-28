import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagTower

noncomputable section
namespace JointTopology.Bundles.FiniteSmooth
open Grass Frames SmoothFrames SmoothGrass FlagTower
open SmoothManifolds.ModelData SmoothManifolds.MapData
open Specs.Geo0702.Core.Principal
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  {n d t m N : ℕ}

/-- Local product diffeomorphisms over the projection, on the supplied topologies. -/
def LocallyProduct (S : Manifold n .euclidean X) (T : Manifold d .euclidean Y)
    (L : Manifold t .euclidean F) (p : Y → X) : Prop :=
  IsSmooth T S p ∧ ∀ x, ∃ (U : Set X) (h : IsOpen U) (c : Continuous p)
    (e : (p ⁻¹' U) ≃ₜ (U × F))
    (P : PrincipalProduct (c := .euclidean) (openManifold S U h) L),
    let A := openManifold T (p ⁻¹' U) (h.preimage c)
    x ∈ U ∧ (∀ z, (e z).1.val = p z.val) ∧
    IsSmooth A P.manifold e ∧ IsSmooth P.manifold A e.symm

abbrev Torus (m : ℕ) := Fin m → rotationGroup 2

def slot (i : Fin m) (j : Fin 2) : Fin (2*m) :=
  ⟨2*i.val+j.val, by omega⟩

/-- Ordered pairs of adjacent columns of a positive orthonormal frame.
Each pair is taken modulo its own SO(2). -/
structure OrientedBlocks {D : SmoothGrass.Geometry ℝ N (2*m)}
    (O : OrientedGeometry D) (Q : Type) [TopologicalSpace Q] where
  rho : Torus m →* rotationGroup (2*m)
  blocks : ∀ g v i j, (rho g).val.val v (slot i j) =
    (g i).val.val (fun k => v (slot i k)) j
  dimQ : ℕ
  model : Manifold dimQ .euclidean Q
  groupModel : MatrixModel ((isometryGroup ℝ (2*m)).subtype.comp
    ((rotationGroup (2*m)).subtype.comp rho))
  principal : Principal groupModel model (Stiefel ℝ (2*m) ↑N)
  action : ∀ a g, principal.action.act a g = Grass.right a (rho g).val
  compatible : IsSmooth principal.totalManifold O.charts.bundle.totalManifold id ∧
    IsSmooth O.charts.bundle.totalManifold principal.totalManifold id
  proj : Q → Oriented (2*m) ↑N
  over : ∀ a, proj (principal.proj a) = orientedSpan a
  fiberDim : ℕ
  fiber : Manifold fiberDim .euclidean (rotationGroup (2*m) ⧸ rho.range)
  bundle : LocallyProduct O.model model fiber proj
  planes : Fin m → Q → Oriented 2 ↑N
  pairs : ∀ a i, ∃ b : Stiefel ℝ 2 ↑N, orientedSpan b = planes i (principal.proj a) ∧
    ∀ j, columns b j = columns a (slot i j)
  smooth : ∀ {E : SmoothGrass.Geometry ℝ N 2} (P : OrientedGeometry E) i,
    IsSmooth model P.model (planes i)
  sum : ∀ q, (⨆ i, (forget (planes i q)).space) = (forget (proj q)).space
  orthogonal : ∀ q i j, i ≠ j → ∀ v ∈ (forget (planes i q)).space,
    ∀ w ∈ (forget (planes j q)).space,
      pairing (n := N) (fun k => v k.val) (fun k => w k.val) = 0

def realType : Prop := ∀ {N m : ℕ}, 0 < m → ∀ {D : SmoothGrass.Geometry ℝ N (2*m)}
  (O : OrientedGeometry D), ∃ (Q : Type) (_ : TopologicalSpace Q), Nonempty (OrientedBlocks O Q)

variable {V : VBundle ℂ X} {S : Manifold n .euclidean X}
abbrev Levels (g : V.Metric) (k : ℕ) := Stage g (ContinuousMap.id X) k

/-- Smooth simultaneous orthonormal frames for the lines and remaining complement. -/
def Adapted (A : Lift S V) (g : V.Metric) {k : ℕ} (h : k ≤ V.rank)
    (T : Manifold d .euclidean (Levels g k)) : Prop :=
  ∀ a, ∃ (U : Set (Levels g k)) (b : ∀ z : Levels g k, Std ℂ V.rank ≃ₗ[ℂ] V.E z.base),
    IsOpen U ∧ a ∈ U ∧
    (∀ z ∈ U, ∀ v w, g.inner z.base (b z v) (b z w) = pairing v w) ∧
    (∀ z ∈ U, ∀ i : Fin k, (z.lines i).val =
      Submodule.span ℂ {b z (Pi.single (Fin.castLE h i) 1)}) ∧
    ∀ v, ManifoldSmoothOn T.smoothStructure.val A.B.totalManifold.smoothStructure.val
      (fun z => A.total.symm ⟨z.base,b z v⟩) U

structure Tower (A : Lift S V) (g : V.Metric) where
  dimension : ℕ → ℕ
  level : ∀ k, k ≤ V.rank → Manifold (dimension k) .euclidean (Levels g k)
  base : ∀ k h, IsSmooth (level k h) S Stage.base
  start : ∃ e : Levels g 0 ≃ₜ X, (∀ a, e a = a.base) ∧
    IsSmooth S (level 0 (Nat.zero_le _)) e.symm
  adapted : ∀ k h, Adapted A g h (level k h)
  step : ∀ k (h : k+1 ≤ V.rank), ∃ (p : Levels g (k+1) → Levels g k)
    (r : ℕ) (P : Projective.Geometry ℂ (V.rank-(k+1)) r),
    (∀ a, ∃ u, p a = ⟨a.base,fun i => a.lines i.castSucc,u⟩) ∧
    LocallyProduct (level k (Nat.le_of_succ_le h)) (level (k+1) h) P.model p
  flags : Manifold (dimension V.rank) .euclidean (Flag V)
  identify : Flag V ≃ₜ Levels g V.rank
  forward : IsSmooth flags (level V.rank le_rfl) identify
  inverse : IsSmooth (level V.rank le_rfl) flags identify.symm
  incidence : ∀ a : Flag V, ∃ (L : Fin V.rank → Line ℂ (V.E a.base)) (u : _),
    identify a = ⟨a.base,L,u⟩ ∧ ∀ j, a.flag.spaces j = initial L j.val
  full : ∀ a : Levels g V.rank, initial a.lines V.rank = ⊤
  projection : ∃ (F : Type) (_ : TopologicalSpace F) (r : ℕ) (L : Manifold r .euclidean F),
    LocallyProduct S flags L Flag.base

def complexType : Prop := ∀ {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X} (A : Lift S V)
    (g : V.Metric), Regular A (some g) → Nonempty (Tower A g)

end JointTopology.Bundles.FiniteSmooth
