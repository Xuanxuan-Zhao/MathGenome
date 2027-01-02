import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section
open Bundle JointTopology Set
open scoped Bundle
namespace IndexGeometry.TOP05

variable {𝕜 : Type} [RCLike 𝕜] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Level {I : Type} [TopologicalSpace I] (f : C(X,I)) (i : I) := {x : X // f x = i}

structure PlaneBundle (𝕜 : Type) [RCLike 𝕜] (X : Type*) [TopologicalSpace X] where
  rank : C(X, ℕ)
  part : ∀ n, VBundle 𝕜 (Level rank n)
  dimension : ∀ n, (part n).rank = n

namespace PlaneBundle

variable (V W : PlaneBundle 𝕜 X)

abbrev Fiber (x : X) := (V.part (V.rank x)).E ⟨x,rfl⟩
abbrev Total := Σ n, (V.part n).Total
def proj (p : V.Total) : X := p.2.1.val

def point (x : X) (v : V.Fiber x) : V.Total := ⟨V.rank x, ⟨⟨x,rfl⟩, v⟩⟩

def vector (p : V.Total) : V.Fiber (V.proj p) := by
  obtain ⟨n,⟨⟨x,h⟩,v⟩⟩ := p
  subst n
  exact v

structure MapOver (D : PlaneBundle 𝕜 Y) (f : C(X,Y)) where
  linear : ∀ x, V.Fiber x →ₗ[𝕜] D.Fiber (f x)
  continuous : Continuous (fun p : V.Total =>
    D.point (f (V.proj p)) (linear (V.proj p) (V.vector p)))

def Hom := V.MapOver W (ContinuousMap.id X)

structure Iso where
  hom : V.Hom W
  inv : W.Hom V
  left : ∀ x v, inv.linear x (hom.linear x v) = v
  right : ∀ x w, hom.linear x (inv.linear x w) = w

abbrev Metric := ∀ n, (V.part n).Metric

def inner (g : V.Metric) (x : X) (u v : V.Fiber x) : 𝕜 :=
  (g (V.rank x)).inner ⟨x,rfl⟩ v u

def trivial (𝕜 : Type) [RCLike 𝕜] (X : Type*) [TopologicalSpace X] (r : ℕ) :
    PlaneBundle 𝕜 X where
  rank := ContinuousMap.const X r
  part n := VBundle.trivial 𝕜 _ n
  dimension n := by change Module.finrank 𝕜 (Fin n → 𝕜) = n; simp

def pullback (f : C(Y,X)) : PlaneBundle 𝕜 Y where
  rank := V.rank.comp f
  part n := (V.part n).pullback
    ⟨fun x => ⟨f x.val,x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  dimension := V.dimension

abbrev chart (D : VBundle 𝕜 X) (a : X) := trivializationAt D.F D.E a

/-- Signs of the standard local frames, locally constant within each chart.
The two signs are retained also in rank zero. -/
structure FrameOrientation (D : VBundle ℝ X) where
  sign : ∀ a, C((chart D a).baseSet, Bool)
  compatible : ∀ a b x (ha : x ∈ (chart D a).baseSet) (hb : x ∈ (chart D b).baseSet),
    sign a ⟨x,ha⟩ = sign b ⟨x,hb⟩ ↔
      0 < LinearMap.det ((chart D a).coordChangeL ℝ (chart D b) x).toLinearEquiv.toLinearMap

abbrev Orientation (D : PlaneBundle ℝ X) := ∀ n, FrameOrientation (D.part n)

def alternating (D H : VBundle 𝕜 X) (k : ℕ) : VBundle 𝕜 X where
  F := D.F [⋀^Fin k]→L[𝕜] H.F
  E := fun x => D.E x [⋀^Fin k]→L[𝕜] H.E x
  finiteF := by
    have : FiniteDimensional 𝕜 (D.F [⋀^Fin k]→ₗ[𝕜] H.F) :=
      FiniteDimensional.of_injective exteriorPower.alternatingMapLinearEquiv.toLinearMap
        exteriorPower.alternatingMapLinearEquiv.injective
    exact FiniteDimensional.of_injective ContinuousAlternatingMap.toAlternatingMapLinear
      ContinuousAlternatingMap.toAlternatingMap_injective

def forms (D : VBundle 𝕜 X) (k : ℕ) := alternating D (VBundle.scalar 𝕜 X) k

/-- Change the model of each chart to the same coordinate space. -/
def coordinates (D : VBundle 𝕜 X) (n : ℕ) (h : D.rank = n) :
    D.F ≃L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_pi, Fintype.card_fin]; exact h)

def standardCore (D : VBundle 𝕜 X) (n : ℕ) (h : D.rank = n) :
    VectorBundleCore 𝕜 X (Fin n → 𝕜) X where
  baseSet a := (chart D a).baseSet
  isOpen_baseSet a := (chart D a).open_baseSet
  indexAt := id
  mem_baseSet_at := FiberBundle.mem_baseSet_trivializationAt D.F D.E
  coordChange a b x := ((coordinates D n h).arrowCongr (coordinates D n h))
    ((chart D a).coordChangeL 𝕜 (chart D b) x).toContinuousLinearMap
  continuousOn_coordChange a b :=
    ((coordinates D n h).arrowCongr (coordinates D n h)).continuous.comp_continuousOn
      (continuousOn_coordChange 𝕜 (chart D a) (chart D b))
  coordChange_self a x hx v := by
    rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hx,hx⟩]
    simp
  coordChange_comp a b c x hx v := by
    rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hx.1.2,hx.2⟩,
        ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ hx.1,
        ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hx.1.1,hx.2⟩]
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]

namespace Assembly
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]
  (f : C(X,I)) (D : ∀ i, VBundle 𝕜 (Level f i)) (n : ℕ)

def outputRank : C(X,ℕ) :=
  ⟨fun x => (D (f x)).rank, (continuous_of_discreteTopology
    (f := fun i => (D i).rank)).comp f.continuous⟩

abbrev Base := Level (outputRank f D) n
abbrev Index := Σ i, {_a : Level f i // (D i).rank = n}

def domain (a : Index f D n) : Set (Base f D n) :=
  {x | ∃ h : f x.val = a.1, (⟨x.val,h⟩ : Level f a.1) ∈ (chart (D a.1) a.2.val).baseSet}

theorem domain_open (a : Index f D n) : IsOpen (domain f D n a) := by
  have ho : IsOpen {x | f x = a.1} :=
    (isOpen_discrete ({a.1} : Set I)).preimage f.continuous
  have he : domain f D n a = (Subtype.val : Base f D n → X) ⁻¹'
      (Subtype.val '' (chart (D a.1) a.2.val).baseSet) := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨⟨_,h⟩,hx,rfl⟩
    · rintro ⟨⟨y,h⟩,hy,e⟩
      change y = x.val at e
      subst y
      exact ⟨h,hy⟩
  rw [he]
  exact (ho.isOpenMap_subtype_val _ (chart (D a.1) a.2.val).open_baseSet).preimage
    continuous_subtype_val

open Classical in
def transition (a b : Index f D n) (x : Base f D n) :
    (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  if e : b.1 = a.1 then
    if h : f x.val = a.1 then
      (standardCore (D a.1) n a.2.property).coordChange a.2.val
        (e ▸ b.2.val : Level f a.1) ⟨_,h⟩
    else 0
  else 0

theorem same {i : I} (a b : {_a : Level f i // (D i).rank = n})
    (x : Base f D n) (h : f x.val = i) :
    transition f D n ⟨i,a⟩ ⟨i,b⟩ x =
      (standardCore (D i) n a.property).coordChange a.val b.val ⟨_,h⟩ := by
  simp [transition,h]

def core : VectorBundleCore 𝕜 (Base f D n) (Fin n → 𝕜) (Index f D n) where
  baseSet := domain f D n
  isOpen_baseSet := domain_open f D n
  indexAt x := ⟨f x.val, ⟨⟨x.val,rfl⟩,x.property⟩⟩
  mem_baseSet_at x := ⟨rfl, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  coordChange := transition f D n
  coordChange_self := by
    rintro ⟨i,a⟩ x ⟨h,hx⟩ v
    rw [same f D n a a x h]
    exact (standardCore (D i) n a.property).coordChange_self _ _ hx v
  coordChange_comp := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ x ⟨⟨⟨h,ha⟩,⟨hj,hb⟩⟩,⟨hk,hc⟩⟩ v
    have ej : j = i := hj.symm.trans h
    have ek : k = i := hk.symm.trans h
    subst j k
    rw [same f D n a b x h, same f D n b c x h, same f D n a c x h]
    exact (standardCore (D i) n a.property).coordChange_comp a.val b.val c.val
      ⟨_,h⟩ ⟨⟨ha,hb⟩,hc⟩ v
  continuousOn_coordChange := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : j = i
    · subst j
      rw [continuousOn_iff_continuous_domRestrict]
      let S := domain f D n ⟨i,a⟩ ∩ domain f D n ⟨i,b⟩
      let g : S → Level f i := fun x => ⟨x.val.val,x.property.1.choose⟩
      have cg : Continuous g :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      refine (((standardCore (D i) n a.property).continuousOn_coordChange a.val b.val
        ).comp_continuous cg (fun x => ⟨x.property.1.choose_spec,x.property.2.choose_spec⟩)).congr ?_
      intro x
      exact (same f D n a b x.val x.property.1.choose).symm
    · rintro x ⟨⟨hi,_⟩,⟨hj,_⟩⟩
      exact (e (hj.symm.trans hi)).elim

def assemble : PlaneBundle 𝕜 X where
  rank := outputRank f D
  part m := {
    F := Fin m → 𝕜
    E := (core f D m).Fiber
    addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Fin m → 𝕜))
    smulE := fun _ => inferInstanceAs (ContinuousSMul 𝕜 (Fin m → 𝕜)) }
  dimension m := by change Module.finrank 𝕜 (Fin m → 𝕜) = m; simp

end Assembly

def dual : PlaneBundle 𝕜 X :=
  Assembly.assemble V.rank (fun i => (V.part i).dual)

def underlyingReal (D : PlaneBundle ℂ X) : PlaneBundle ℝ X :=
  Assembly.assemble D.rank (fun i => (D.part i).underlyingReal)

def jointLeft (i : ℕ × ℕ) : VBundle 𝕜 (Level (V.rank.prodMk W.rank) i) :=
  (V.part i.1).pullback ⟨fun x => ⟨x.val,congrArg Prod.fst x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def jointRight (i : ℕ × ℕ) : VBundle 𝕜 (Level (V.rank.prodMk W.rank) i) :=
  (W.part i.2).pullback ⟨fun x => ⟨x.val,congrArg Prod.snd x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def sum : PlaneBundle 𝕜 X :=
  Assembly.assemble (V.rank.prodMk W.rank)
    (fun i => (jointLeft V W i).sum (jointRight V W i))

def tensor : PlaneBundle 𝕜 X :=
  Assembly.assemble (V.rank.prodMk W.rank)
    (fun i => (jointLeft V W i).tensor (jointRight V W i))

def exteriorDual (k : ℕ) : PlaneBundle 𝕜 X :=
  Assembly.assemble V.rank (fun i => forms (V.part i) k)

def exterior (k : ℕ) : PlaneBundle 𝕜 X :=
  Assembly.assemble V.rank (fun i => (forms (V.part i) k).dual)

/-- Coordinates in the chart selected by the assembly at x. -/
def Assembly.fiberEquiv {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (f : C(X,I)) (D : ∀ i, VBundle 𝕜 (Level f i)) (x : X) :
    (D (f x)).E ⟨x,rfl⟩ ≃L[𝕜] (assemble f D).Fiber x :=
  (VectorBundle.continuousLinearEquivAt 𝕜 (D (f x)).F (D (f x)).E ⟨x,rfl⟩).trans
    (coordinates (D (f x)) _ rfl)

open scoped TensorProduct

def tensorEquiv (x : X) : V.Fiber x ⊗[𝕜] W.Fiber x ≃ₗ[𝕜] (V.tensor W).Fiber x :=
  let i := (V.rank x, W.rank x)
  ((jointLeft V W i).tensorEquiv (jointRight V W i) ⟨x,rfl⟩).trans
    (Assembly.fiberEquiv (V.rank.prodMk W.rank)
      (fun j => (jointLeft V W j).tensor (jointRight V W j)) x).toLinearEquiv

theorem multilinear_continuous (D : VBundle 𝕜 X) (x : X) (k : ℕ)
    (m : MultilinearMap 𝕜 (fun _ : Fin k => D.E x) 𝕜) : Continuous m := by
  let b := Module.finBasis 𝕜 (D.E x)
  let N := Module.finrank 𝕜 (D.E x)
  have e : ⇑m = fun v => ∑ r : Fin k → Fin N,
      (∏ j, b.coord (r j) (v j)) • m (fun j => b (r j)) := by
    funext v
    have h := m.map_sum (α := fun _ => Fin N) (fun j i => b.repr (v j) i • b i)
    simp only [Module.Basis.sum_repr] at h
    rw [h]
    exact Finset.sum_congr rfl fun r _ =>
      m.map_smul_univ (fun j => b.coord (r j) (v j)) (fun j => b (r j))
  rw [e]
  exact continuous_finsetSum _ fun r _ =>
    (continuous_finsetProd _ fun j _ =>
      (b.coord (r j)).continuous_of_finiteDimensional.comp (continuous_apply j)).smul
        continuous_const

def formsEquiv (D : VBundle 𝕜 X) (x : X) (k : ℕ) :
    (forms D k).E x ≃ₗ[𝕜] Module.Dual 𝕜 (⋀[𝕜]^k (D.E x)) := by
  let e : (D.E x [⋀^Fin k]→L[𝕜] 𝕜) ≃ₗ[𝕜] (D.E x [⋀^Fin k]→ₗ[𝕜] 𝕜) :=
    LinearEquiv.ofBijective ContinuousAlternatingMap.toAlternatingMapLinear
      ⟨ContinuousAlternatingMap.toAlternatingMap_injective, fun a =>
        ⟨{ a with cont := multilinear_continuous D x k a.toMultilinearMap }, rfl⟩⟩
  exact e.trans exteriorPower.alternatingMapLinearEquiv

def exteriorEquiv (x : X) (k : ℕ) :
    (⋀[𝕜]^k (V.Fiber x)) ≃ₗ[𝕜] (V.exterior k).Fiber x :=
  let D := V.part (V.rank x)
  let y : Level V.rank (V.rank x) := ⟨x,rfl⟩
  let c : Module.Dual 𝕜 ((forms D k).E y) ≃ₗ[𝕜] (forms D k).dual.E y :=
    (LinearMap.toContinuousLinearMap : ((forms D k).E y →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] ((forms D k).E y →L[𝕜] 𝕜))
  (((Module.evalEquiv 𝕜 (⋀[𝕜]^k (D.E y))).trans (formsEquiv D y k).dualMap).trans c).trans
    (Assembly.fiberEquiv V.rank (fun i => (forms (V.part i) k).dual) x).toLinearEquiv

end PlaneBundle
namespace BundleSpec

def signature {α : Sort u} (_ : α) := α

def PlaneBundleType.{u} := signature (@PlaneBundle.{u})
def PlaneBundleValue.{u} := @PlaneBundle.{u}
def FiberType.{u} := signature (@PlaneBundle.Fiber.{u})
def TotalType.{u} := signature (@PlaneBundle.Total.{u})
def projType.{u} := signature (@PlaneBundle.proj.{u})
def pointType.{u} := signature (@PlaneBundle.point.{u})
def vectorType.{u} := signature (@PlaneBundle.vector.{u})
def MapOverType.{u,v} := signature (@PlaneBundle.MapOver.{u,v})
def MapOverValue.{u,v} := @PlaneBundle.MapOver.{u,v}
def HomType.{u} := signature (@PlaneBundle.Hom.{u})
def IsoType.{u} := signature (@PlaneBundle.Iso.{u})
def IsoValue.{u} := @PlaneBundle.Iso.{u}
def MetricType.{u} := signature (@PlaneBundle.Metric.{u})
def innerType.{u} := signature (@PlaneBundle.inner.{u})
def FrameOrientationType.{u} := signature (@PlaneBundle.FrameOrientation.{u})
def FrameOrientationValue.{u} := @PlaneBundle.FrameOrientation.{u}
def OrientationType.{u} := signature (@PlaneBundle.Orientation.{u})
def trivialType.{u} := signature (@PlaneBundle.trivial.{u})
def pullbackType.{u,v} := signature (@PlaneBundle.pullback.{u,v})
def underlyingRealType.{u} := signature (@PlaneBundle.underlyingReal.{u})
def dualType.{u} := signature (@PlaneBundle.dual.{u})
def sumType.{u} := signature (@PlaneBundle.sum.{u})
def tensorType.{u} := signature (@PlaneBundle.tensor.{u})
def exteriorDualType.{u} := signature (@PlaneBundle.exteriorDual.{u})
def exteriorType.{u} := signature (@PlaneBundle.exterior.{u})
def tensorEquivType.{u} := signature (@PlaneBundle.tensorEquiv.{u})
def exteriorEquivType.{u} := signature (@PlaneBundle.exteriorEquiv.{u})

end BundleSpec
end IndexGeometry.TOP05
