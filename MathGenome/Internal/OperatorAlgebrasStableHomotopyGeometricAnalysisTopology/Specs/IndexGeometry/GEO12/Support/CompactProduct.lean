import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold Topology ContDiff
namespace IndexGeometry.GEO12.CompactProduct
open LinearMap Module LiftBundleGeometry Psi Set

section
variable {E F H K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
/-- E,F are the ++ and -- components, H,K the -+ and +- components. -/
structure Block (E F H K : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K] where
  A : E →ₗ[ℂ] H
  D : F →ₗ[ℂ] K
  B : E →ₗ[ℂ] K
  C : F →ₗ[ℂ] H

namespace Block
variable (T : Block E F H K)

def graded : (E × F) →ₗ[ℂ] (H × K) :=
  (T.A.coprod (-T.C)).prod (T.B.coprod T.D)

/-- Straight interpolation only changes the horizontal entries. -/
def interpolate (T R : Block E F H K) (t : ℝ) : Block E F H K :=
  ⟨((1-t : ℝ) : ℂ) • T.A + (t : ℂ) • R.A,
   ((1-t : ℝ) : ℂ) • T.D + (t : ℂ) • R.D, T.B, T.C⟩
end Block
end
section
variable (d : BundleData)
/-- Use the common model of the tangent spaces to compare chart values without casts. -/
def basePull (m : d.M) (l : Module.Dual ℝ (Model d.X)) : Cotangent d.M m :=
  let f := mfderiv d.M.model d.X.model (fun z : d.M => d.Z.base z) m
  l.comp f.toLinearMap

/-- Fixed splitting obtained by averaging *covectors* before applying α.
Local derivatives outside their charts have zero weight. -/
def horizontalProjection (m : d.M) :
    Cotangent d.M m →ₗ[ℝ] Module.Dual ℝ (Model d.X) :=
  ∑ i, (d.P.φ i (d.Z.base m))^2 •
    (show Cotangent d.M m →ₗ[ℝ] Module.Dual ℝ (Model d.X) from
      { toFun := fun ξ => HorizontalCov d.Z i (d.Z.base m) (d.Z.read i m) ξ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

def fixedHorizontal (h : Symbol d.D.total d.H.total) : Symbol d.D.total d.H.total :=
  fun m ξ => h m (basePull d m (horizontalProjection d m ξ))

end
section Twists
variable {G : CompactGroup} {X : Manifold}
    (P : Principal G X) (E : SmoothBundle X ℂ)
    {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G.G U)

/-- Smooth sections of E tensor the associated bundle for ρ. Rows are
indexed by a frame center, a point of the principal bundle, and a coordinate. -/
def twisted : Submodule ℂ (X → P.Q → Fin E.rank → U) where
  carrier := {r |
    (∀ a q k, r a q k = ∑ j,
      E.coord a (P.π q) ((E.coord (P.π q) (P.π q)).symm (Pi.single j 1)) k • r (P.π q) q j) ∧
    (∀ a q k g, ρ g (r a (P.right q g) k) = r a q k) ∧
    ∀ i a k (f : Module.Dual ℂ U), ScalarOn X (P.U i ∩ E.patch a)
      (fun x => f (r a (P.sec i x) k))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, smul_zero, Finset.sum_const_zero, map_zero]
    exact ⟨by intros; trivial, by intros; trivial, fun _ _ _ _ => contMDiffOn_const⟩
  add_mem' := by
    rintro r t ⟨hr,gr,sr⟩ ⟨ht,gt,st⟩
    refine ⟨?_,?_,?_⟩
    · intro a q k
      simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hr a q k) (ht a q k)
    · intro a q k g
      simp only [Pi.add_apply,map_add,gr,gt]
    · intro i a k f
      simp only [Pi.add_apply,map_add]
      exact (sr i a k f).add (st i a k f)
  smul_mem' := by
    rintro c r ⟨hr,gr,sr⟩
    refine ⟨?_,?_,?_⟩
    · intro a q k
      simp only [Pi.smul_apply]
      rw [hr a q k,Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    · intro a q k g
      simp only [Pi.smul_apply,map_smul,gr]
    · intro i a k f
      simp only [Pi.smul_apply,map_smul]
      exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ c)) (sr i a k f)
end Twists
section Representation
variable {G : CompactGroup} {X : Manifold}
    {P : Principal G X} {E F : SmoothBundle X ℂ}
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G.G U} {σ : Representation ℂ G.G V}

open Classical in
/-- Chart description of the base twist. The inputs are cut off before
applying A. The output is read back at q with the inverse gauge. -/
def TwistGraph (A : Action E F) (r : twisted P E ρ) (t : twisted P F ρ) : Prop :=
  ∃ u : Fin P.n → Module.Dual ℂ U → E.sections,
    (∀ i f x, (u i f).val x = if x ∈ P.U i then
      (P.φ i x : ℂ) • (E.coord x x).symm (fun k => f (r.val x (P.sec i x) k)) else 0) ∧
    ∀ a q k (f : Module.Dual ℂ U), f (t.val a q k) =
      ∑ i, if P.π q ∈ P.U i then
        (P.φ i (P.π q) : ℂ) * F.coord a (P.π q)
          ((A (u i (f.comp (ρ (P.gauge i q)⁻¹)))).val (P.π q)) k else 0

end Representation
section Functoriality
variable {G : CompactGroup} {X : Manifold}
    (P : Principal G X) {E F : SmoothBundle X ℂ} (A : Action E F)
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G.G U) (σ : Representation ℂ G.G V)

/-- Intrinsic twisted null space. Its definition does not use the total
fibration, vertical operator, metrics or adjoints. -/
def solutions : Submodule ℂ (twisted P E ρ) where
  carrier := {r | TwistGraph A r (0 : twisted P F ρ)}
  zero_mem' := by
    refine ⟨fun _ _ => 0,?_,?_⟩
    · intro i f x
      simp only [Submodule.coe_zero,Pi.zero_apply,map_zero]
      split
      · change 0 = (P.φ i x : ℂ) • (E.coord x x).symm 0
        rw [map_zero,smul_zero]
      · rfl
    · intro a q k f
      simp
  add_mem' := by
    rintro r s ⟨u,hu,ho⟩ ⟨v,hv,hp⟩
    refine ⟨fun i f => u i f + v i f,?_,?_⟩
    · intro i f x
      simp only [Submodule.coe_add,Pi.add_apply,hu,hv,map_add]
      split
      · rw [← Pi.add_def,map_add,smul_add]
      · rw [add_zero]
    · intro a q k f
      have e := congrArg₂ (· + ·) (ho a q k f) (hp a q k f)
      rw [← Finset.sum_add_distrib] at e
      simp only [Submodule.coe_zero,Pi.zero_apply,map_zero,add_zero] at e ⊢
      refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
      split
      · simp only [map_add,Submodule.coe_add,Pi.add_apply,mul_add]
      · rw [add_zero]
  smul_mem' := by
    rintro c r ⟨u,hu,ho⟩
    refine ⟨fun i f => c • u i f,?_,?_⟩
    · intro i f x
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,hu,map_smul]
      split
      · rw [← Pi.smul_def,map_smul,smul_comm]
      · rw [smul_zero]
    · intro a q k f
      have e := congrArg (c • ·) (ho a q k f)
      rw [Finset.smul_sum] at e
      simp only [Submodule.coe_zero,Pi.zero_apply,map_zero,smul_zero] at e ⊢
      refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
      split
      · simp only [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
        ring
      · rw [smul_zero]

end Functoriality

section
variable {M : Manifold} {D T : SmoothBundle M ℂ}

/-- The smooth operator and its formal adjoint, with their chiral symbols. -/
structure AdjointData (P : Action D T) (σ : Symbol D T) where
  δ : PositiveDensity M
  μ : Sobolev.DensityMeasure δ
  h : D.Metric
  k : T.Metric
  op : Action T D
  sym : Symbol T D
  principal : PrincipalSymbol 1 op sym
  invertible : ∀ x ξ, ξ ≠ 0 → Function.Bijective (sym x ξ)
  dual : ∀ x ξ, ξ ≠ 0 → ∀ v w, k.h x (σ x ξ v) w = h.h x v (sym x ξ w)
  adj : ∀ s t, Sobolev.l2Pair μ k univ (P s).val t.val =
    Sobolev.l2Pair μ h univ s.val (op t).val

/-- A direct sum presentation identifies sections pointwise. -/
structure SumBundle (D T : SmoothBundle M ℂ) where
  bundle : SmoothBundle M ℂ
  fiber : ∀ x, (D.fiber x × T.fiber x) ≃ₗ[ℂ] bundle.fiber x
  join : (D.sections × T.sections) ≃ₗ[ℂ] bundle.sections
  pointwise : ∀ s x, (join s).val x = fiber x (s.1.val x, s.2.val x)
end

structure Corners (d : BundleData) where
  fourth : Coeff d.Z d.E' d.R
  a : AdjointData d.A d.α
  b : AdjointData d.B d.β
  equiv : Intertwines d.R d.L b.op

namespace Corners
variable {d : BundleData} (c : Corners d)
def mp : BundleData :=
  { d with
    E := d.E', E' := d.E, D := d.H, H := d.D, W := c.fourth,
    A := c.a.op, α := c.a.sym, pa := c.a.principal, ea := c.a.invertible }

def pm : BundleData :=
  { d with
    V := d.V', V' := d.V, L := d.R, R := d.L, D := d.W, H := c.fourth,
    W := d.D, B := c.b.op, β := c.b.sym, pb := c.b.principal, eb := c.b.invertible,
    equiv := c.equiv }

def mm : BundleData :=
  { d with
    E := d.E', E' := d.E, V := d.V', V' := d.V, L := d.R, R := d.L,
    D := c.fourth, H := d.W, W := d.H, A := c.a.op, B := c.b.op,
    α := c.a.sym, β := c.b.sym, pa := c.a.principal, pb := c.b.principal,
    ea := c.a.invertible, eb := c.b.invertible, equiv := c.equiv }
end Corners

structure Lift (d : BundleData) where
  hor : Action d.D.total d.H.total
  ver : Action d.D.total d.W.total
  h : Symbol d.D.total d.H.total
  w : Symbol d.D.total d.W.total
  actions : SliceLift d hor ver
  symbols : LiftedSymbol d h w
  limits : (∃ Q a, Approximation hor h Q a) ∧ (∃ R b, Approximation ver w R b)

structure Grid {d : BundleData} (c : Corners d) where
  pp : Lift d
  mm : Lift c.mm
  mp : Lift c.mp
  pm : Lift c.pm

namespace Grid
variable {d : BundleData} {c : Corners d} (p : Grid c)
def plus : Block d.D.total.sections c.fourth.total.sections d.H.total.sections d.W.total.sections :=
  ⟨p.pp.hor,p.mm.hor,p.pp.ver,p.mm.ver⟩
def minus : Block d.H.total.sections d.W.total.sections d.D.total.sections c.fourth.total.sections :=
  ⟨p.mp.hor,p.pm.hor,-p.mp.ver,-p.pm.ver⟩

def patched (m : d.M) (ξ : Cotangent d.M m) :
    Block (d.D.total.fiber m) (c.fourth.total.fiber m) (d.H.total.fiber m) (d.W.total.fiber m) :=
  ⟨p.pp.h m ξ,p.mm.h m ξ,p.pp.w m ξ,p.mm.w m ξ⟩
def fixed (m : d.M) (ξ : Cotangent d.M m) :
    Block (d.D.total.fiber m) (c.fourth.total.fiber m) (d.H.total.fiber m) (d.W.total.fiber m) :=
  ⟨fixedHorizontal d p.pp.h m ξ, fixedHorizontal c.mm p.mm.h m ξ,p.pp.w m ξ,p.mm.w m ξ⟩

def path (S : SumBundle d.D.total c.fourth.total) (T : SumBundle d.H.total d.W.total)
    (t : ℝ) : Symbol S.bundle T.bundle := fun m ξ =>
  (T.fiber m).toLinearMap.comp (((p.patched m ξ).interpolate (p.fixed m ξ) t).graded.comp
    (S.fiber m).symm.toLinearMap)

def operator (S : SumBundle d.D.total c.fourth.total) (T : SumBundle d.H.total d.W.total) :
    Action S.bundle T.bundle :=
  T.join.toLinearMap.comp (p.plus.graded.comp S.join.symm.toLinearMap)
end Grid

/-- A realization of the associated tensor bundle. No frame for U is fixed.
The evaluations at q identify the fiber as E rows with entries in U. -/
structure TwistModel {G : CompactGroup} {X : Manifold} (P : Principal G X)
    (E : SmoothBundle X ℂ) {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G.G U) where
  bundle : SmoothBundle X ℂ
  rows : ∀ (a : X) q, bundle.fiber (P.π q) ≃ₗ[ℂ] (Fin E.rank → U)
  read : bundle.sections ≃ₗ[ℂ] twisted P E ρ
  eval : ∀ s a q, (read s).val a q = rows a q (s.val _)

section
variable {G : CompactGroup} {X : Manifold} {E F : SmoothBundle X ℂ}
    (P : Principal G X) (A : Action E F) (α : Symbol E F)
    {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G.G U)

def TwistIndex (i : ℤ) : Prop :=
  ∃ (S : TwistModel P E ρ) (T : TwistModel P F ρ)
    (B : Action S.bundle T.bundle) (β : Symbol S.bundle T.bundle),
    (∀ s, TwistGraph A (S.read s) (T.read (B s))) ∧
    PrincipalSymbol 1 B β ∧ Elliptic 1 B ∧ D01_01.HasIndex 1 B i ∧
    ∀ q (ξ : Cotangent X (P.π q)), ξ ≠ 0 → ∀ v k,
      T.rows (P.π q) q (β _ ξ v) k =
        ∑ j, F.coord (P.π q) (P.π q) (α _ ξ
          ((E.coord (P.π q) (P.π q)).symm (Pi.single j 1))) k • S.rows (P.π q) q v j

def Counts (A' : Action F E) (i : ℤ) :=
  FiniteDimensional ℂ (solutions P A ρ) ∧ FiniteDimensional ℂ (solutions P A' ρ) ∧
    i = (finrank ℂ (solutions P A ρ) : ℤ) - finrank ℂ (solutions P A' ρ)

def KernelAction {r : BaseAction G X} (e : LinearAction r E)
    {B : Action E F} (π : Representation ℂ G.G (ker B)) :=
  ∀ g v, Translates e g v.val (π g v).val
end

namespace Grid
variable {d : BundleData} {c : Corners d} (p : Grid c)

def normSq {M : Manifold} {T : SmoothBundle M ℂ} {δ : PositiveDensity M}
    (μ : Sobolev.DensityMeasure δ) (h : T.Metric) (s : T.sections) :=
  (Sobolev.l2Pair μ h univ s.val s.val).re

def Energy : Prop :=
  ∃ (δ : PositiveDensity d.M) (μ : Sobolev.DensityMeasure δ)
    (u : d.D.total.Metric) (v : c.fourth.total.Metric)
    (h : d.H.total.Metric) (k : d.W.total.Metric),
    (∀ x y, Sobolev.l2Pair μ h univ (p.plus.graded x).1.val y.1.val +
      Sobolev.l2Pair μ k univ (p.plus.graded x).2.val y.2.val =
      Sobolev.l2Pair μ u univ x.1.val (p.minus.graded y).1.val +
      Sobolev.l2Pair μ v univ x.2.val (p.minus.graded y).2.val) ∧
    (∀ x y, normSq μ h (p.plus.graded (x,y)).1 + normSq μ k (p.plus.graded (x,y)).2 =
      normSq μ h (p.pp.hor x) + normSq μ k (p.mm.hor y) +
      (normSq μ k (p.pp.ver x) + normSq μ h (p.mm.ver y))) ∧
    (∀ x y, normSq μ u (p.minus.graded (x,y)).1 + normSq μ v (p.minus.graded (x,y)).2 =
      normSq μ u (p.mp.hor x) + normSq μ v (p.pm.hor y) +
      (normSq μ v (p.mp.ver x) + normSq μ u (p.pm.ver y)))

def SymbolIndex (i : ℤ) : Prop :=
  ∃ (S : SumBundle d.D.total c.fourth.total) (T : SumBundle d.H.total d.W.total),
    (∃ Q a, Approximation (p.operator S T) (p.path S T 0) Q a) ∧
    (∀ b j, ContinuousOn
      (fun z : ℝ × d.M × (Fin d.M.dim → ℝ) × (Fin S.bundle.rank → ℂ) =>
        T.bundle.coord b z.2.1 (p.path S T z.1 z.2.1 (dualCoord b z.2.1 z.2.2.1)
          ((S.bundle.coord b z.2.1).symm z.2.2.2)) j)
      (Icc 0 1 ×ˢ operatorPatch S.bundle T.bundle b ×ˢ univ)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ m ξ, ξ ≠ 0 → Function.Bijective (p.path S T t m ξ)) ∧
    D01_01.HasIndex 1 (p.operator S T) i ∧
    FiniteDimensional ℂ (ker p.plus.graded) ∧ FiniteDimensional ℂ (ker p.minus.graded) ∧
    Nonempty (((d.H.total.sections × d.W.total.sections) ⧸ LinearMap.range p.plus.graded)
      ≃ₗ[ℂ] ker p.minus.graded) ∧
    i = (finrank ℂ (ker p.plus.graded) : ℤ) - finrank ℂ (ker p.minus.graded)
end Grid

namespace Grid
variable {d : BundleData} {c : Corners d} (p : Grid c)

def Split : Prop :=
  (∀ x y, p.plus.graded (x,y) = 0 ↔
    (p.pp.hor x = 0 ∧ p.pp.ver x = 0) ∧ (p.mm.hor y = 0 ∧ p.mm.ver y = 0)) ∧
  (∀ x y, p.minus.graded (x,y) = 0 ↔
    (p.mp.hor x = 0 ∧ p.mp.ver x = 0) ∧ (p.pm.hor y = 0 ∧ p.pm.ver y = 0))

def Result : Prop :=
  p.Energy ∧ p.Split ∧
  (∀ m l, horizontalProjection d m (basePull d m l) = l) ∧
  FiniteDimensional ℂ (ker d.B) ∧ FiniteDimensional ℂ (ker c.b.op) ∧
  ∃ (ρ : Representation ℂ d.K.G (ker d.B)) (σ : Representation ℂ d.K.G (ker c.b.op))
    (i j : ℤ), KernelAction (B := d.B) d.L ρ ∧ KernelAction (B := c.b.op) d.R σ ∧
    TwistIndex (U := ↥(ker d.B)) d.P d.A d.α ρ i ∧
    TwistIndex (U := ↥(ker c.b.op)) d.P d.A d.α σ j ∧
    Counts (U := ↥(ker d.B)) d.P d.A ρ c.a.op i ∧
    Counts (U := ↥(ker c.b.op)) d.P d.A σ c.a.op j ∧
    Nonempty (ker p.plus.graded ≃ₗ[ℂ]
      (solutions (U := ↥(ker d.B)) d.P d.A ρ × solutions (U := ↥(ker c.b.op)) d.P c.a.op σ)) ∧
    Nonempty (ker p.minus.graded ≃ₗ[ℂ]
      (solutions (U := ↥(ker d.B)) d.P c.a.op ρ × solutions (U := ↥(ker c.b.op)) d.P d.A σ)) ∧
    p.SymbolIndex (i-j)
end Grid

section
variable {G : CompactGroup} {M : Manifold} {r : BaseAction G M}
  {D E F H : SmoothBundle M ℂ}

def PairTranslates (a : LinearAction r D) (b : LinearAction r E)
    (g : G.G) (s t : D.sections × E.sections) :=
  Translates a g s.1 t.1 ∧ Translates b g s.2 t.2

def PairAction (a : LinearAction r D) (b : LinearAction r E)
    {T : (D.sections × E.sections) →ₗ[ℂ] (F.sections × H.sections)}
    (π : Representation ℂ G.G (ker T)) :=
  ∀ g v, PairTranslates a b g v.val (π g v).val

def CokerAction {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (act : G.G → V → V → Prop) (T : U →ₗ[ℂ] V) (S : V →ₗ[ℂ] U)
    (π : Representation ℂ G.G (ker S)) : Prop :=
  ∃ e : (V ⧸ LinearMap.range T) ≃ₗ[ℂ] ker S,
    ∀ g v w, act g v w → e ((LinearMap.range T).mkQ w) = π g (e ((LinearMap.range T).mkQ v))
end

def External {d : BundleData} (J : ProductAction d) {c : Corners d} (p : Grid c) : Prop :=
  ∃ Z : LinearAction J.z c.fourth.total,
    TensorAction c.fourth J.i J.globalChart J.e' J.f' Z J.product ∧
    Intertwines J.e' J.e c.a.op ∧ Intertwines J.f' J.f c.b.op ∧
    (∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) ∧
    FiniteDimensional ℂ (ker d.A) ∧ FiniteDimensional ℂ (ker c.a.op) ∧
    ∃ (a : Representation ℂ J.group.G (ker d.A)) (a' : Representation ℂ J.group.G (ker c.a.op))
      (b : Representation ℂ J.group.G (ker d.B)) (b' : Representation ℂ J.group.G (ker c.b.op))
      (u : Representation ℂ J.group.G (ker p.plus.graded))
      (v : Representation ℂ J.group.G (ker p.minus.graded)),
      KernelAction (B := d.A) J.e a ∧ KernelAction (B := c.a.op) J.e' a' ∧
      KernelAction (B := d.B) J.f b ∧ KernelAction (B := c.b.op) J.f' b' ∧
      PairAction (T := p.plus.graded) J.src Z u ∧ PairAction (T := p.minus.graded) J.hor J.ver v ∧
      CokerAction (G := J.group) (Translates J.e') d.A c.a.op a' ∧
      CokerAction (G := J.group) (Translates J.f') d.B c.b.op b' ∧
      CokerAction (G := J.group) (PairTranslates J.hor J.ver) p.plus.graded p.minus.graded v ∧
      ∀ g, trace ℂ _ (u g) - trace ℂ _ (v g) =
        (trace ℂ _ (a g) - trace ℂ _ (a' g)) * (trace ℂ _ (b g) - trace ℂ _ (b' g))

def Reduces {M : Manifold} {D T : SmoothBundle M ℂ} (m : ℝ) (P : Action D T)
    (σ : Symbol D T) (Q : Action D D) : Prop :=
  ∃ (g : RiemannianMetric M) (i : ℤ),
    PrincipalSymbol (1-m) Q (OrderChange.radial g D (1-m)) ∧ Function.Bijective Q ∧
    Elliptic 1 (P.comp Q) ∧ PrincipalSymbol 1 (P.comp Q)
      (fun x ξ => (σ x ξ).comp (OrderChange.radial g D (1-m) x ξ)) ∧
    D01_01.HasIndex m P i ∧ D01_01.HasIndex 1 (P.comp Q) i

namespace Spec

def reduction : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {m : ℝ} {P : Action D T} {σ : Symbol D T}, Elliptic m P → PrincipalSymbol m P σ →
    ∃ Q, Reduces m P σ Q

def equivariantReduction : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {m : ℝ} {P : Action D T} {σ : Symbol D T}, Elliptic m P → PrincipalSymbol m P σ →
    ∀ {G : CompactGroup} {r : BaseAction G M} (a : LinearAction r D) (b : LinearAction r T),
    Intertwines a b P → ∃ Q, Reduces m P σ Q ∧ Intertwines a a Q ∧ Intertwines a b (P.comp Q)

def liftGrid : Prop := ∀ (d : BundleData) (c : Corners d), Nonempty (Grid c)

def compact : Prop := ∀ d : BundleData, ∃ (c : Corners d) (p : Grid c), p.Result

def external : Prop := ∀ d : BundleData, Subsingleton d.K.G → ∀ J : ProductAction d,
  ∃ (c : Corners d) (p : Grid c), p.Result ∧ External J p

def virtual : Prop := ∀ {G : CompactGroup} {X : Manifold}
    (P : Principal G X) {E F : SmoothBundle X ℂ} (A : Action E F) (B : Action F E)
    {U V U' V' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V'] [Module ℂ V']
    (ρ : Representation ℂ G.G U) (σ : Representation ℂ G.G V)
    (ρ' : Representation ℂ G.G U') (σ' : Representation ℂ G.G V') (i j k l : ℤ),
    Counts P A ρ B i → Counts P A σ B j → Counts P A ρ' B k → Counts P A σ' B l →
    ∀ L : (U × V') ≃ₗ[ℂ] (U' × V),
      (∀ g u, L (ρ.prod σ' g u) = ρ'.prod σ g (L u)) → i-j = k-l
end Spec
end IndexGeometry.GEO12.CompactProduct
