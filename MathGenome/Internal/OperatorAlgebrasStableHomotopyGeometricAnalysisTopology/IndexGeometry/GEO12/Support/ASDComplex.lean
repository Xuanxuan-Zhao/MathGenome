import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDHodge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Geometry.Manifold.Algebra.SMul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Tactic.NoncommRing

noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem descend {V : Type} [AddCommGroup V] [Module ℝ V] {Z R H : Submodule ℝ V}
    (hz : H ≤ Z) (hr : R ≤ Z) (fin : FiniteDimensional ℝ (H × H))
    (rep : ∀ z : V × V, z.1 ∈ Z → z.2 ∈ Z →
      ∃! h : H × H, z.1 - h.1.val ∈ R ∧ z.2 - h.2.val ∈ R) :
    Descent Z R H := by
  let := fin
  refine ⟨hz, hr, fin, rep, FiniteDimensional.of_surjective
    (LinearMap.fst ℝ H H) (fun h => ⟨(h,0),rfl⟩), ?_⟩
  intro z h
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,uniq⟩ := rep (z,0) h Z.zero_mem
  exact ⟨a,ha,fun c hc => congrArg Prod.fst (uniq (c,b) ⟨hc,hb⟩)⟩

variable {M : Manifold} {r : ℕ} {x : M} {U : Set M}
  {A B : Form M r 1} {f : Form M r 0}

def val0 (f : Form M r 0) (y : M) := f y Fin.elim0

lemma zero_eval (f : Form M r 0) (v : Fin 0 → Tangent M x) : f x v = val0 f x := by
  unfold val0
  rw [Subsingleton.elim v (Fin.elim0 : Fin 0 → Tangent M x)]

lemma first_formula (A : Form M r 1) (f : Form M r 0) (X : TangentField M) :
    dA A f x (fun _ => X x) =
      dir X (val0 f) x + (ev A X x * val0 f x - val0 f x * ev A X x) := by
  simp only [dA, exteriorD, gradedBracket, wedge, zero_eval, alt1]
  simp [ev, dir]

lemma second_formula (A B : Form M r 1) (v : Fin 2 → Tangent M x) :
    let X := extend x (v 0)
    let Y := extend x (v 1)
    dA A B x v = dir X (ev B Y) x - dir Y (ev B X) x +
      (ev A X x * ev B Y x - ev A Y x * ev B X x +
      (ev B X x * ev A Y x - ev B Y x * ev A X x)) := by
  dsimp only
  rw [dA, exteriorD, Fin.sum_univ_two, gradedBracket, wedge, perms2, wedge, perms2]
  simp only [alt1, dir, ext_self]
  simp
  unfold ev
  simp only [ext_self]
  abel

lemma square (op : IsOpen U) (a : SmoothOnForm U A) (s : SmoothOnForm U f)
    (h : ∀ y ∈ U, ∀ v, B y v = dA A f y v) (hx : x ∈ U)
    (v : Fin 2 → Tangent M x) :
    dA A B x v = curvatureAt A x (v 0) (v 1) * val0 f x -
      val0 f x * curvatureAt A x (v 0) (v 1) := by
  have fs : ∀ᶠ y in 𝓝 x, S y (val0 f) := by
    filter_upwards [op.mem_nhds hx] with y hy
    intro i j
    have e := (s U op (Set.Subset.refl _) Fin.elim0 (fun i => Fin.elim0 i) i j).contMDiffAt
      (op.mem_nhds hy)
    simp only [zero_eval] at e
    exact e
  have eq (Y : TangentField M) :
      ev B Y =ᶠ[𝓝 x] dir Y (val0 f) + (ev A Y * val0 f - val0 f * ev A Y) := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact (h y hy (fun _ => Y y)).trans (first_formula A f Y)
  have sf := fs.self_of_nhds
  have de (X : TangentField M) (u : Tangent M x) :
      dir X (ev B (extend x u)) x =
      dir X (dir (extend x u) (val0 f)) x +
      (dir X (ev A (extend x u)) x * val0 f x + ev A (extend x u) x * dir X (val0 f) x -
      (dir X (val0 f) x * ev A (extend x u) x + val0 f x * dir X (ev A (extend x u)) x)) := by
    have sa := evS op a hx (extVF u)
    have l := sa.times sf
    have m := sf.times sa
    rw [dir_congr (eq (extend x u)), dir_add (sf.along (extVF u).self_of_nhds).md
      (l.minus m).md, dir_sub l.md m.md, dir_mul sa sf, dir_mul sf sa]
  rw [second_formula, curv, Rext]
  rw [de, de, commute fs (v 0) (v 1), (eq (extend x (v 0))).self_of_nhds,
    (eq (extend x (v 1))).self_of_nhds]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  noncomm_ring

theorem complex_property {G : StructureGroup r} {P : Principal M G}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {C : M → Form M r 1} (asd : AntiSelfDual P g o dim C)
    {V₀ : Submodule ℝ (Loc M r 0)} {V₁ : Submodule ℝ (Loc M r 1)}
    {V₂ : Submodule ℝ (Loc M r 2)} {D : V₀ →ₗ[ℝ] V₁} {T : V₁ →ₗ[ℝ] V₂}
    (s₀ : Sections P V₀) (s₂ : PlusSections P g o dim V₂)
    (hd : ∀ u a x, x ∈ P.patch a → ∀ v, (D u).val a x v = dA (C a) (u.val a) x v)
    (ht : ∀ b a x, x ∈ P.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
        ∀ v, z v = dA (C a) (b.val a) x v) (u : V₀) : T (D u) = 0 := by
  apply Subtype.ext
  funext a x
  change (T (D u)).val a x = 0
  by_cases hx : x ∈ P.patch a
  · obtain ⟨F,hF,hstar⟩ := asd.2 a
    obtain ⟨z,m,⟨w,hw,hp,_⟩,hz⟩ := ht (D u) a x hx
    have sq (v : Fin 2 → Tangent M x) :
        z v = F x v * val0 (u.val a) x - val0 (u.val a) x * F x v := by
      rw [hz, hF.2 x hx v]
      exact square (P.opened a) (asd.1.1 a).1 (((s₀ _).mp u.property).1.1 a).1
        (fun y hy => hd u a y hy) hx v
    have neg : hodgeStar g o x (show 2+2=M.dim from dim.symm) z (-z) := by
      intro b hb
      have e := hstar x hx b hb
      simp only [neg_apply] at e ⊢
      rw [sq, sq, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← e]
      simp
      abel
    have eq := (Support.HodgeSquare.starSquare g o x
      (show 2+2=M.dim from dim.symm) z).1.unique hw neg
    rw [hp, eq, add_neg_cancel, smul_zero]
  · exact ((s₂ _).mp (T (D u)).property).2.1 a x hx

section
variable {E F H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

theorem symbol_exact (e : E →ₗ[ℝ] F) (c : F →ₗ[ℝ] E) (p : F →ₗ[ℝ] H)
    (long : Function.Bijective (fun a => c (e a))) (zero : ∀ a, p (e a) = 0)
    (full : Function.Bijective (fun b => (c b, p b))) :
    Function.Injective (iSymbol e) ∧
    (∀ b, iSymbol p b = 0 ↔ b ∈ Set.range (iSymbol e)) ∧
    Function.Surjective (iSymbol p) ∧
    Function.Bijective (fun b => (iSymbol c b, iSymbol p b)) := by
  have ker (b : F) (h : p b = 0) : ∃ a, e a = b := by
    obtain ⟨a,ha⟩ := long.2 (c b)
    exact ⟨a,full.1 (Prod.ext ha ((zero a).trans h.symm))⟩
  have onto (a : E) (z : H) : ∃ b, c b = a ∧ p b = z := by
    obtain ⟨b,h⟩ := full.2 (a,z)
    exact ⟨b,Prod.mk.inj h⟩
  have bij : Function.Bijective (fun b => (iSymbol c b, iSymbol p b)) := by
    constructor
    · rintro ⟨a,b⟩ ⟨u,v⟩ h
      simp only [iSymbol, Prod.mk.injEq, neg_inj] at h
      exact Prod.ext (full.1 (Prod.ext h.1.2 h.2.2)) (full.1 (Prod.ext h.1.1 h.2.1))
    · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩
      obtain ⟨y,hy,ky⟩ := onto (-a) (-u)
      obtain ⟨x,hx,kx⟩ := onto b v
      exact ⟨(x,y), by simp [iSymbol,hy,ky,hx,kx]⟩
  refine ⟨?_,?_,?_,bij⟩
  · rintro ⟨a,b⟩ ⟨u,v⟩ h
    simp only [iSymbol, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext (long.1 (congrArg c h.2)) (long.1 (congrArg c h.1))
  · rintro ⟨x,y⟩
    constructor
    · intro h
      have hy : p y = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
      obtain ⟨a,ha⟩ := ker x (congrArg Prod.snd h)
      obtain ⟨b,hb⟩ := ker y hy
      exact ⟨(b,-a), by simp [iSymbol,ha,hb]⟩
    · rintro ⟨a,h⟩
      rw [← h]
      simp [iSymbol,zero]
  · intro z
    obtain ⟨b,h⟩ := bij.2 (0,z)
    exact ⟨b,congrArg Prod.snd h⟩
end

variable {G : StructureGroup r} {P : Principal M G} {k : ℕ}
    {ξ : Cotangent M x} {φ : M → ℝ}

lemma dir_test {g : M → Mat r} (h : Test ξ φ) (s : S x g) (X : TangentField M) :
    dir X (φ • g) x = ξ (X x) • g x := by
  rw [dir_smul ((h.1.contMDiffAt (univ_mem)).mdifferentiableAt (by simp)) s.md,
    h.2.1, zero_smul, zero_add, ← h.2.2]
  rfl

lemma first_test (op : IsOpen U) (hx : x ∈ U) (s : SmoothOnForm U f)
    (h : Test ξ φ) (A : Form M r 1) (v : Fin 1 → Tangent M x) :
    dA A (fun y => φ y • f y) x v = ξ (v 0) • val0 f x := by
  have sf : S x (val0 f) := by
    intro i j
    have e := (s U op (Set.Subset.refl _) Fin.elim0 (fun i => Fin.elim0 i) i j).contMDiffAt
      (op.mem_nhds hx)
    simp only [zero_eval] at e
    exact e
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  conv => lhs; rw [hv]
  have e := first_formula (x := x) A (fun y => φ y • f y) (extend x (v 0))
  rw [ext_self] at e
  rw [e, show val0 (fun y => φ y • f y) = φ • val0 f from rfl, dir_test h sf]
  simp [h.2.1]

lemma second_test (op : IsOpen U) (hx : x ∈ U) (s : SmoothOnForm U B)
    (h : Test ξ φ) (A : Form M r 1) (v : Fin 2 → Tangent M x) :
    dA A (fun y => φ y • B y) x v =
      ξ (v 0) • B x ![v 1] - ξ (v 1) • B x ![v 0] := by
  have eq (X : TangentField M) : ev (fun y => φ y • B y) X = φ • ev B X := rfl
  rw [second_formula]
  simp only [eq, dir_test h (evS op s hx (extVF _)), alt1]
  simp [ev,h.2.1]

variable {V₀ : Submodule ℝ (Loc M r 0)} {V₁ : Submodule ℝ (Loc M r 1)}
    {V₂ : Submodule ℝ (Loc M r 2)} {C : M → Form M r 1}
    {E : Submodule ℝ (FormAt x (Mat r) 0)} {F : Submodule ℝ (FormAt x (Mat r) 1)}
    {H : Submodule ℝ (FormAt x (Mat r) 2)}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

theorem symbol_first {D : V₀ →ₗ[ℝ] V₁} (s : Sections P V₀)
    (hd : ∀ u a x, x ∈ P.patch a → ∀ v, (D u).val a x v = dA (C a) (u.val a) x v)
    (e : E →ₗ[ℝ] F) (he : ∀ b v, (e b).val v = ξ (v 0) • b.val Fin.elim0) :
    SymbolOf P D ξ e := by
  intro a hx u b hb φ h
  refine ⟨⟨_, BundleConstruction.stable s _ h.1 u⟩, rfl, ?_⟩
  apply AlternatingMap.ext
  intro v
  rw [hd _ a x hx v, he]
  have hu := (((s _).mp u.property).1.1 a).1
  exact (first_test (P.opened a) hx hu h (C a) v).trans (by rw [val0,hb])

theorem symbol_second {T : V₁ →ₗ[ℝ] V₂} (s : Sections P V₁)
    (ht : ∀ b a x, x ∈ P.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
        ∀ v, z v = dA (C a) (b.val a) x v)
    (p : F →ₗ[ℝ] H) (hp : ∀ b, ∃ z m, Split g o dim x z (p b).val m ∧
        ∀ v, z v = ξ (v 0) • b.val ![v 1] - ξ (v 1) • b.val ![v 0]) :
    SymbolOf P T ξ p := by
  intro a hx u b hb φ h
  let w : V₁ := ⟨_, BundleConstruction.stable s _ h.1 u⟩
  refine ⟨w,rfl,?_⟩
  obtain ⟨z,m,⟨l,hl,el,_⟩,hz⟩ := ht w a x hx
  obtain ⟨y,n,⟨k,hk,ek,_⟩,hy⟩ := hp b
  have hu := (((s _).mp u.property).1.1 a).1
  have zy : z = y := by
    apply AlternatingMap.ext
    intro v
    rw [hz,hy]
    exact (second_test (P.opened a) hx hu h (C a) v).trans (by rw [hb])
  subst y
  rw [el,ek,(Support.HodgeSquare.starSquare g o x
    (show 2+2=M.dim from dim.symm) z).1.unique hl hk]

def forms (P : Principal M G) (k : ℕ) : Submodule ℝ (Loc M r k) where
  carrier := {u | AdjointForm P u ∧ ∀ a x, x ∉ P.patch a → u a x = 0}
  zero_mem' := by
    refine ⟨⟨fun a => ⟨?_,fun _ _ _ => G.lie.zero_mem⟩,?_⟩,fun _ _ _ => rfl⟩
    · intro W _ _ X _ i j
      exact contMDiffOn_const
    · intro a b x hx v
      simp
  add_mem' := by
    rintro u v ⟨⟨l,t⟩,z⟩ ⟨⟨l',t'⟩,z'⟩
    refine ⟨⟨fun a => ⟨?_,fun x hx w => G.lie.add_mem ((l a).2 x hx w) ((l' a).2 x hx w)⟩,
      ?_⟩,?_⟩
    · intro W hw sub X h i j
      exact ((l a).1 W hw sub X h i j).add ((l' a).1 W hw sub X h i j)
    · intro a b x hx w
      change u b x w + v b x w = _ * (u a x w + v a x w) * _
      rw [t a b x hx w, t' a b x hx w, mul_add, add_mul]
    · intro a x hx
      simp [z a x hx,z' a x hx]
  smul_mem' := by
    rintro c u ⟨⟨l,t⟩,z⟩
    refine ⟨⟨fun a => ⟨?_,fun x hx w => G.lie.smul_mem c ((l a).2 x hx w)⟩,?_⟩,?_⟩
    · intro W hw sub X h i j
      exact (contMDiffOn_const (c := c) (I := M.model) (I' := 𝓘(ℝ,ℝ))).smul ((l a).1 W hw sub X h i j)
    · intro a b x hx w
      change c • u b x w = _ * (c • u a x w) * _
      rw [t a b x hx w, mul_smul_comm, smul_mul_assoc]
    · intro a x hx
      simp [z a x hx]

theorem sections_forms (P : Principal M G) (k : ℕ) : Sections P (forms P k) :=
  fun _ => Iff.rfl

def selfDual (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (x : M) (r : ℕ) : Submodule ℝ (FormAt x (Mat r) 2) where
  carrier := {b | SD g o dim b}
  zero_mem' := by intro b _; simp
  add_mem' := by
    intro u v hu hv b hb
    simp only [add_apply, hu b hb, hv b hb, smul_add]
  smul_mem' := by
    intro c u hu b hb
    simp only [smul_apply, hu b hb]
    exact smul_comm _ _ _

def plusForms (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) : Submodule ℝ (Loc M r 2) where
  carrier := {u | u ∈ forms P 2 ∧ ∀ a x, x ∈ P.patch a → u a x ∈ selfDual g o dim x r}
  zero_mem' := ⟨(forms P 2).zero_mem,fun _ x _ => (selfDual g o dim x r).zero_mem⟩
  add_mem' := fun hu hv => ⟨(forms P 2).add_mem hu.1 hv.1,fun a x hx =>
    (selfDual g o dim x r).add_mem (hu.2 a x hx) (hv.2 a x hx)⟩
  smul_mem' := fun c _ hu => ⟨(forms P 2).smul_mem c hu.1,fun a x hx =>
    (selfDual g o dim x r).smul_mem c (hu.2 a x hx)⟩

theorem sections_plus (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) : PlusSections P g o dim (plusForms P g o dim) :=
  fun _ => and_assoc

def epsilon (G : StructureGroup r) (ξ : Cotangent M x) :
    BundleConstruction.lieFiber G 0 x →ₗ[ℝ] BundleConstruction.lieFiber G 1 x where
  toFun b := ⟨AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
    (ξ.smulRight (b.val Fin.elim0)), fun v =>
      G.lie.smul_mem (ξ (v 0)) (b.property Fin.elim0)⟩
  map_add' a b := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact smul_add (ξ (v 0)) (a.val Fin.elim0) (b.val Fin.elim0)
  map_smul' c a := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact smul_comm (ξ (v 0)) c (a.val Fin.elim0)

def contraction (G : StructureGroup r) (g : RiemannianMetric M) (ξ : Cotangent M x) :
    BundleConstruction.lieFiber G 1 x →ₗ[ℝ] BundleConstruction.lieFiber G 0 x where
  toFun b := ⟨AlternatingMap.constOfIsEmpty ℝ _ _ (-b.val ![sharp g x ξ]),
    fun _ => G.lie.neg_mem (b.property _)⟩
  map_add' a b := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact neg_add _ _
  map_smul' c a := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact (smul_neg c (a.val ![sharp g x ξ])).symm

lemma longitudinal (G : StructureGroup r) (g : RiemannianMetric M)
    (hn : ξ (sharp g x ξ) ≠ 0) :
    Function.Bijective (fun b => contraction G g ξ (epsilon G ξ b)) := by
  have eq : (fun b => contraction G g ξ (epsilon G ξ b)) =
      (fun b : BundleConstruction.lieFiber G 0 x => (-ξ (sharp g x ξ)) • b) := by
    funext b
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    rw [Subsingleton.elim v (Fin.elim0 : Fin 0 → Tangent M x)]
    exact (neg_smul (ξ (sharp g x ξ)) (b.val Fin.elim0)).symm
  rw [eq]
  exact ⟨fun _ _ h => smul_right_injective _ (neg_ne_zero.mpr hn) h,
    fun b => ⟨(-ξ (sharp g x ξ))⁻¹ • b,smul_inv_smul₀ (neg_ne_zero.mpr hn) b⟩⟩

theorem sharp_eq (g : RiemannianMetric M) (ξ : Cotangent M x) :
    g.g x (sharp g x ξ) = ξ := by
  apply (basis x).ext
  intro i
  rw [g.symm]
  exact Transport.Native.sharp_basis g x ξ i

theorem sharp_positive (g : RiemannianMetric M) (h : ξ ≠ 0) :
    0 < ξ (sharp g x ξ) := by
  have hn : sharp g x ξ ≠ 0 := by
    intro e
    apply h
    exact (sharp_eq g ξ).symm.trans (by rw [e,map_zero])
  simpa only [sharp_eq] using g.positive x _ hn

def exteriorOne (ξ : Cotangent M x) (b : FormAt x (Mat r) 1) :
    FormAt x (Mat r) 2 where
  toFun v := ξ (v 0) • b ![v 1] - ξ (v 1) • b ![v 0]
  map_update_add' := by
    let l := (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm b
    have e (y : Tangent M x) : b ![y] = l y := by
      change b ![y] = b (fun _ => y)
      congr 1
      funext i
      fin_cases i
      rfl
    intro _ v i u w
    fin_cases i <;> simp [Function.update,e,map_add,add_smul,smul_add] <;> abel
  map_update_smul' := by
    let l := (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm b
    have e (y : Tangent M x) : b ![y] = l y := by
      change b ![y] = b (fun _ => y)
      congr 1
      funext i
      fin_cases i
      rfl
    intro _ v i c w
    fin_cases i <;> simp [Function.update,e,map_smul,smul_sub,smul_smul,mul_comm]
  map_eq_zero_of_eq' := by
    intro v i j h ne
    have e : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [e,sub_self]

def starTwo (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (x : M) (r : ℕ) : Module.End ℝ (FormAt x (Mat r) 2) :=
  let h := fun b : FormAt x (Mat r) 2 =>
    (Support.HodgeSquare.starSquare g o x (show 2+2=M.dim from dim.symm) b).1
  { toFun := fun b => (h b).exists.choose
    map_add' := by
      intro a b
      apply (h (a+b)).unique (h _).exists.choose_spec
      intro c hc
      simp only [add_apply,(h a).exists.choose_spec c hc,(h b).exists.choose_spec c hc,smul_add]
    map_smul' := by
      intro t b
      apply (h (t • b)).unique (h _).exists.choose_spec
      intro c hc
      simp only [RingHom.id_apply]
      simp only [(h b).exists.choose_spec c hc, smul_apply]
      exact smul_comm _ _ _ }

lemma star_spec (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (b : FormAt x (Mat r) 2) :
    hodgeStar g o x (show 2+2=M.dim from dim.symm) b (starTwo g o dim x r b) :=
  (Support.HodgeSquare.starSquare g o x (show 2+2=M.dim from dim.symm) b).1.exists.choose_spec

lemma star_lie (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    {b : FormAt x (Mat r) 2} (hb : b ∈ BundleConstruction.lieFiber G 2 x) :
    starTwo g o dim x r b ∈ BundleConstruction.lieFiber G 2 x := by
  obtain ⟨c,hc,_⟩ := (Support.HodgeSquare.starSquare g o x
    (show 2+2=M.dim from dim.symm) (b.codRestrict G.lie hb)).1
  have e : starTwo g o dim x r b = G.lie.subtype.compAlternatingMap c := by
    apply (Support.HodgeSquare.starSquare g o x
      (show 2+2=M.dim from dim.symm) b).1.unique (star_spec g o dim b)
    intro a ha
    rw [LinearMap.compAlternatingMap_apply, hc a ha]
    rfl
  rw [e]
  exact fun v => (c v).property

def project (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (x : M) (r : ℕ) : Module.End ℝ (FormAt x (Mat r) 2) :=
  (2:ℝ)⁻¹ • (LinearMap.id + starTwo g o dim x r)

lemma project_mem (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    {b : FormAt x (Mat r) 2} (hb : b ∈ BundleConstruction.lieFiber G 2 x) :
    project g o dim x r b ∈ BundleConstruction.plusFiber G g o dim x := by
  let S := starTwo g o dim x r
  have sq : S (S b) = b := by
    have h := (Support.HodgeSquare.starSquare g o x
      (show 2+2=M.dim from dim.symm) b).2 _ (star_spec g o dim b)
    rw [show (-1:ℝ)^(2*2) = 1 by norm_num, one_smul] at h
    exact (Support.HodgeSquare.starSquare g o x (show 2+2=M.dim from dim.symm)
      (S b)).1.unique (star_spec g o dim (S b)) h
  refine ⟨(BundleConstruction.lieFiber G 2 x).smul_mem _
    ((BundleConstruction.lieFiber G 2 x).add_mem hb (star_lie g o dim hb)),?_⟩
  have e : S (project g o dim x r b) = project g o dim x r b := by
    change S ((2:ℝ)⁻¹ • (b + S b)) = (2:ℝ)⁻¹ • (b + S b)
    rw [map_smul,map_add,sq,add_comm]
  have h := star_spec g o dim (project g o dim x r b)
  rw [show starTwo g o dim x r = S from rfl,e] at h
  exact h

lemma exteriorOne_apply (ξ : Cotangent M x) (b : FormAt x (Mat r) 1) (v : Fin 2 → Tangent M x) :
    exteriorOne ξ b v = ξ (v 0) • b ![v 1] - ξ (v 1) • b ![v 0] := rfl

def projectedWedge (G : StructureGroup r) (g : RiemannianMetric M)
    (o : Orientation M) (dim : M.dim = 4) (ξ : Cotangent M x) :
    BundleConstruction.lieFiber G 1 x →ₗ[ℝ] BundleConstruction.plusFiber G g o dim x where
  toFun b := ⟨project g o dim x r (exteriorOne ξ b.val), project_mem g o dim
    (fun v => G.lie.sub_mem (G.lie.smul_mem _ (b.property _)) (G.lie.smul_mem _ (b.property _)))⟩
  map_add' a b := by
    have h : exteriorOne ξ (a.val+b.val) = exteriorOne ξ a.val + exteriorOne ξ b.val := by
      apply AlternatingMap.ext
      intro v
      simp only [exteriorOne_apply,add_apply,smul_add]
      abel
    exact Subtype.ext ((congrArg (project g o dim x r) h).trans (map_add _ _ _))
  map_smul' c a := by
    have h : exteriorOne ξ (c • a.val) = c • exteriorOne ξ a.val := by
      apply AlternatingMap.ext
      intro v
      simp only [exteriorOne_apply,smul_apply,smul_sub,smul_smul,mul_comm]
    exact Subtype.ext ((congrArg (project g o dim x r) h).trans (map_smul _ _ _))

theorem projected_formula (G : StructureGroup r) (g : RiemannianMetric M)
    (o : Orientation M) (dim : M.dim = 4) (ξ : Cotangent M x) (b : BundleConstruction.lieFiber G 1 x) :
    ∃ z m, Split g o dim x z (projectedWedge G g o dim ξ b).val m ∧
      ∀ v, z v = ξ (v 0) • b.val ![v 1] - ξ (v 1) • b.val ![v 0] :=
  ⟨exteriorOne ξ b.val, _, ⟨_,star_spec g o dim _,rfl,rfl⟩,fun _ => rfl⟩

theorem projected_zero (G : StructureGroup r) (g : RiemannianMetric M)
    (o : Orientation M) (dim : M.dim = 4) (ξ : Cotangent M x) (b : BundleConstruction.lieFiber G 0 x) :
    projectedWedge G g o dim ξ (epsilon G ξ b) = 0 := by
  have h : exteriorOne ξ (epsilon G ξ b).val = 0 := by
    apply AlternatingMap.ext
    intro v
    change ξ (v 0) • (ξ (v 1) • b.val Fin.elim0) -
      ξ (v 1) • (ξ (v 0) • b.val Fin.elim0) = 0
    rw [smul_comm,sub_self]
  exact Subtype.ext ((congrArg (project g o dim x r) h).trans (map_zero _))

theorem symbols_of_real {D : V₀ →ₗ[ℝ] V₁} {T : V₁ →ₗ[ℝ] V₂} {S : V₁ →ₗ[ℝ] V₀}
    (s₀ : Sections P V₀) (s₁ : Sections P V₁)
    (hd : ∀ u a x, x ∈ P.patch a → ∀ v, (D u).val a x v = dA (C a) (u.val a) x v)
    (ht : ∀ b a x, x ∈ P.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
        ∀ v, z v = dA (C a) (b.val a) x v)
    (test : ∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∃ φ, Test ξ φ)
    (hs : ∀ x (ξ : Cotangent M x), ξ ≠ 0 → SymbolOf P S ξ (contraction G g ξ))
    (bij : ∀ x (ξ : Cotangent M x), ξ ≠ 0 →
      Function.Bijective (fun b => (contraction G g ξ b, projectedWedge G g o dim ξ b))) :
    Symbols P g o dim D T S := by
  intro y η hn
  refine ⟨test y η hn,_,_,_,epsilon G η,projectedWedge G g o dim η,contraction G g η,
    fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,
    symbol_first s₀ hd _ (fun _ _ => rfl),
    symbol_second s₁ ht _ (projected_formula G g o dim η),hs y η hn,
    fun _ _ => rfl,fun _ _ => rfl,projected_formula G g o dim η,?_⟩
  exact symbol_exact _ _ _ (longitudinal G g (sharp_positive g hn).ne')
    (projected_zero G g o dim η) (bij y η hn)

end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

open Support.HodgeSquare

lemma reflect_unit (g : RiemannianMetric M) (u v : Tangent M x)
    (hu : g.g x u u = 1) (hv : g.g x v v = 1) :
    ∃ R : Tangent M x ≃ₗ[ℝ] Tangent M x, R u = v ∧
      ∀ a b, g.g x (R a) (R b) = g.g x a b := by
  by_cases h : u = v
  · exact ⟨LinearEquiv.refl _ _,h,fun _ _ => rfl⟩
  let w := u - v
  have n := (g.positive x w (sub_ne_zero.mpr h)).ne'
  let l := (2 / g.g x w w) • g.g x w
  have e : l w = 2 := by
    simp only [l,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ n]
  refine ⟨Module.reflection e,?_,?_⟩
  · have el : l u = 1 := by
      change 2 / g.g x w w * g.g x w u = 1
      field_simp
      simp only [w,map_sub,LinearMap.sub_apply,hu,hv,g.symm x v u]
      ring
    rw [Module.reflection_apply,el,one_smul]
    exact sub_sub_cancel _ _
  · intro a b
    simp only [Module.reflection_apply,l,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul,g.symm x a w]
    field_simp
    ring

lemma adapted_frame (g : RiemannianMetric M) (dim : M.dim = 4)
    (v : Tangent M x) (hv : v ≠ 0) :
    ∃ (b : Frame M x) (i : Fin M.dim) (c : ℝ), orthonormal g x b ∧ c ≠ 0 ∧ v = c • b i := by
  obtain ⟨a,ha⟩ := existsON g x
  let i : Fin M.dim := ⟨0,by omega⟩
  let c := Real.sqrt (g.g x v v)
  have pos := g.positive x v hv
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  have unit : g.g x (c⁻¹ • v) (c⁻¹ • v) = 1 := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    field_simp
    simp [c,Real.sq_sqrt pos.le]
  obtain ⟨R,hR,isom⟩ := reflect_unit g (a i) _ (by simp [on_iff.mp ha]) unit
  refine ⟨a.map R,i,c,on_iff.mpr ?_,hc,?_⟩
  · intro j k
    simp [isom,on_iff.mp ha]
  · rw [Module.Basis.map_apply,hR,smul_inv_smul₀ hc]

lemma pair_flip (z : FormAt x (Mat r) 2) (u v : Tangent M x) :
    z ![u,v] = -z ![v,u] := by
  have e : ![v,u] ∘ Equiv.swap (0 : Fin 2) 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp
  exact e ▸ z.map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)

lemma star_complement {b : Frame M x} (hb : orthonormal g x b)
    {a z : FormAt x (Mat r) 2} (h : hodgeStar g o x (show 2+2=M.dim from dim.symm) a z)
    (i j : Fin M.dim) (ne : i ≠ j) :
    ∃ k l, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
      (∀ t, t ≠ i → t ≠ j → t = k ∨ t = l) ∧
      (a ![b k,b l] = 0 → z ![b i,b j] = 0) := by
  let R := fun t : Fin 2 => Fin.cast dim.symm (Fin.natAdd 2 t)
  let L := fun t : Fin 2 => Fin.cast dim.symm (Fin.castAdd 2 t)
  have ri : Function.Injective R := by
    intro u v he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : 2+u.val = 2+v.val))
  have inj : Function.Injective ![i,j] := by
    intro u v he
    fin_cases u <;> fin_cases v <;> simp_all
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair R ![i,j] ri inj
  have ei : σ (R 0) = i := hs 0
  have ej : σ (R 1) = j := hs 1
  have dis (u v) : σ (L u) ≠ σ (R v) := by
    apply σ.injective.ne
    intro he
    have hh : u.val = 2 + v.val := congrArg Fin.val he
    omega
  refine ⟨σ (L 0),σ (L 1),ei ▸ dis 0 0,ej ▸ dis 0 1,ei ▸ dis 1 0,ej ▸ dis 1 1,?_,?_⟩
  · intro t ti tj
    obtain ⟨y,rfl⟩ := σ.surjective t
    have h4 : y = L 0 ∨ y = L 1 ∨ y = R 0 ∨ y = R 1 := by
      simp only [Fin.ext_iff,L,R,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,
        Fin.val_one]
      omega
    rcases h4 with rfl|rfl|rfl|rfl <;> simp_all
  · intro ha
    have H := h _ (reindexON hb σ)
    simp only [Module.Basis.reindex_apply,Equiv.symm_symm] at H
    change z (fun t => b (σ (R t))) = _ • a (fun t => b (σ (L t))) at H
    have eR : (fun t => b (σ (R t))) = ![b i,b j] := by
      funext u
      fin_cases u <;> simp [hs]
    have eL : (fun t => b (σ (L t))) = ![b (σ (L 0)),b (σ (L 1))] := by
      funext u
      fin_cases u <;> rfl
    rw [eR,eL,ha,smul_zero] at H
    exact H

lemma two_eval (z : FormAt x (Mat r) 2) (v : Fin 2 → Tangent M x) :
    z v = z ![v 0,v 1] := by
  congr 1
  funext i
  fin_cases i <;> rfl

lemma one_eval (b : FormAt x (Mat r) 1) (v : Fin 1 → Tangent M x) :
    b v = b ![v 0] := by
  congr 1
  funext i
  fin_cases i
  rfl

lemma sd_injective {v : Tangent M x} (hv : v ≠ 0)
    {z : FormAt x (Mat r) 2} (hz : SD g o dim z) (h : z.curryLeft v = 0) : z = 0 := by
  obtain ⟨b,i,c,hb,hc,e⟩ := adapted_frame g dim v hv
  rw [e,map_smul] at h
  have hi := (smul_eq_zero.mp h).resolve_left hc
  have first (u : Tangent M x) : z ![b i,u] = 0 :=
    DFunLike.congr_fun hi ![u]
  have van (j k : Fin M.dim) (hjk : i = j ∨ i = k) : z ![b j,b k] = 0 := by
    rcases hjk with rfl|rfl
    · exact first _
    · rw [pair_flip, first, neg_zero]
  apply b.ext_alternating
  intro t ht
  rw [two_eval]
  change z ![b (t 0),b (t 1)] = 0
  by_cases h0 : i = t 0
  · exact van _ _ (.inl h0)
  by_cases h1 : i = t 1
  · exact van _ _ (.inr h1)
  obtain ⟨j,k,_,_,_,_,cover,imp⟩ := star_complement (dim := dim) hb hz (t 0) (t 1) (ht.ne (by decide))
  exact imp (van _ _ (cover i h0 h1))

lemma star_wedge_horizontal (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (hn : ξ ≠ 0) (u : FormAt x (Mat r) 1) :
    (starTwo g o dim x r (exteriorOne ξ u)).curryLeft (sharp g x ξ) = 0 := by
  have hv : sharp g x ξ ≠ 0 := fun h => (sharp_positive g hn).ne' (by rw [h,map_zero])
  obtain ⟨b,i,c,hb,_,e⟩ := adapted_frame g dim _ hv
  have ker (j) (h : j ≠ i) : ξ (b j) = 0 := by
    rw [← sharp_eq g ξ,e,map_smul,LinearMap.smul_apply,on_iff.mp hb,ite_eq_right h.symm,smul_zero]
  let a := exteriorOne ξ u
  let z := starTwo g o dim x r a
  have van (j) : z ![b i,b j] = 0 := by
    by_cases he : i = j
    · subst j
      exact z.map_eq_zero_of_eq _ (show (![b i,b i] : Fin 2 → Tangent M x) 0 =
        (![b i,b i] : Fin 2 → Tangent M x) 1 from rfl) (by decide)
    obtain ⟨k,l,hk,_,hl,_,_,imp⟩ :=
      star_complement (dim := dim) hb (star_spec g o dim a) i j he
    apply imp
    simp [a,exteriorOne_apply,ker k hk,ker l hl]
  rw [e,map_smul]
  suffices z.curryLeft (b i) = 0 by rw [this,smul_zero]
  apply b.ext_alternating
  intro t _
  rw [one_eval]
  exact van (t 0)

lemma projection_contract (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (hn : ξ ≠ 0) (b : BundleConstruction.lieFiber G 1 x)
    (hc : contraction G g ξ b = 0) :
    (projectedWedge G g o dim ξ b).val.curryLeft (sharp g x ξ) =
      (2:ℝ)⁻¹ • (ξ (sharp g x ξ) • b.val) := by
  have hz : b.val ![sharp g x ξ] = 0 := by
    apply neg_eq_zero.mp
    exact congrArg (fun a : BundleConstruction.lieFiber G 0 x => a.val Fin.elim0) hc
  let a := exteriorOne ξ b.val
  change ((2:ℝ)⁻¹ • (a + starTwo g o dim x r a)).curryLeft _ = _
  rw [AlternatingMap.curryLeft_smul,AlternatingMap.curryLeft_add,LinearMap.smul_apply,
    LinearMap.add_apply,star_wedge_horizontal g o dim hn,add_zero]
  congr 1
  apply AlternatingMap.ext
  intro v
  change ξ (sharp g x ξ) • b.val ![v 0] - ξ (v 0) • b.val ![sharp g x ξ] =
    ξ (sharp g x ξ) • b.val v
  rw [hz,smul_zero,sub_zero,← one_eval b.val v]

theorem combined_bijective (G : StructureGroup r) (g : RiemannianMetric M)
    (o : Orientation M) (dim : M.dim = 4) (hn : ξ ≠ 0) :
    Function.Bijective (fun b => (contraction G g ξ b, projectedWedge G g o dim ξ b)) := by
  let v := sharp g x ξ
  have hv : v ≠ 0 := fun h => (sharp_positive g hn).ne' (by change ξ v = 0; rw [h,map_zero])
  have hq : ξ v ≠ 0 := (sharp_positive g hn).ne'
  let p := projectedWedge G g o dim ξ
  let c := contraction G g ξ
  constructor
  · intro a b he
    obtain ⟨hc,hp⟩ := Prod.mk.inj he
    have eq := projection_contract g o dim hn (a-b) (by rw [map_sub c a b,hc,sub_self])
    rw [map_sub p a b,hp,sub_self] at eq
    change (0 : FormAt x (Mat r) 2).curryLeft v = (2:ℝ)⁻¹ • (ξ v • (a-b).val) at eq
    rw [AlternatingMap.curryLeft_zero,LinearMap.zero_apply] at eq
    have e := (smul_eq_zero.mp eq.symm).resolve_left (by norm_num)
    exact sub_eq_zero.mp (Subtype.ext ((smul_eq_zero.mp e).resolve_left hq))
  · rintro ⟨a,z⟩
    let t : BundleConstruction.lieFiber G 1 x :=
      ⟨z.val.curryLeft v, fun w => z.property.1 (Matrix.vecCons v w)⟩
    have ct : c t = 0 := by
      apply Subtype.ext
      apply AlternatingMap.ext
      intro w
      change -z.val ![v,v] = 0
      rw [z.val.map_eq_zero_of_eq _ (show (![v,v] : Fin 2 → Tangent M x) 0 =
        (![v,v] : Fin 2 → Tangent M x) 1 from rfl) (by decide),neg_zero]
    let b := (ξ v)⁻¹ • ((2:ℝ) • t)
    have cb : c b = 0 := by simp [b,ct]
    have pb : p b = z := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply sd_injective hv (show SD g o dim _ from
        (selfDual g o dim x r).sub_mem (p b).property.2 z.property.2)
      rw [show (p b).val - z.val = (p b).val + (-1:ℝ) • z.val by rw [neg_one_smul ℝ z.val,sub_eq_add_neg],
        AlternatingMap.curryLeft_add,AlternatingMap.curryLeft_smul,LinearMap.add_apply,
        LinearMap.smul_apply]
      have h : (p b).val.curryLeft v = z.val.curryLeft v := by
        rw [projection_contract g o dim hn b cb]
        change (2:ℝ)⁻¹ • (ξ v • ((ξ v)⁻¹ • ((2:ℝ) • t.val))) = t.val
        rw [smul_inv_smul₀ hq,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
      rw [h,neg_one_smul ℝ (z.val.curryLeft v),add_neg_cancel]
    obtain ⟨d,hd⟩ := (longitudinal G g hq).2 a
    refine ⟨epsilon G ξ d + b,Prod.ext ?_ ?_⟩
    · change c (epsilon G ξ d + b) = a
      rw [map_add,cb,add_zero]
      exact hd
    · change p (epsilon G ξ d + b) = z
      rw [map_add,pb,projected_zero,zero_add]

/-- Negative metric trace of the covariant derivative on adjoint one-forms. -/
def adjointOne (g : RiemannianMetric M) (A b : Form M r 1) (x : M) : Mat r :=
  let e := basis x
  Neg.neg (∑ i, ∑ j, (gram g x e)⁻¹ i j •
    (dir (extend x (e j)) (ev b (extend x (e i))) x +
      (part A x (e j) * part b x (e i) - part b x (e i) * part A x (e j)) -
        part b x (leviCivita g (extend x (e i)) x (e j))))

lemma adjoint_test {U : Set M} (op : IsOpen U) (hx : x ∈ U)
    (g : RiemannianMetric M) (A b : Form M r 1) (s : SmoothOnForm U b)
    {φ : M → ℝ} (h : Test ξ φ) :
    adjointOne g A (fun y => φ y • b y) x = -part b x (sharp g x ξ) := by
  have eq (X : TangentField M) : ev (fun y => φ y • b y) X = φ • ev b X := rfl
  have van (v : Tangent M x) : part (fun y => φ y • b y) x v = 0 := by
    change φ x • part b x v = 0
    rw [h.2.1,zero_smul]
  unfold adjointOne
  simp only [eq,van,dir_test h (evS op s hx (extVF _)),mul_zero,zero_mul,sub_zero,
    add_zero,ext_self,lev]
  change _ = -(L b x (sharp g x ξ))
  simp only [sharp,map_sum,map_smul,smul_smul]

theorem symbol_adjoint {P : Principal M G} {V₀ : Submodule ℝ (Loc M r 0)}
    {V₁ : Submodule ℝ (Loc M r 1)} {C : M → Form M r 1} {S : V₁ →ₗ[ℝ] V₀}
    (s : Sections P V₁)
    (hs : ∀ b a x, x ∈ P.patch a → ∀ v, (S b).val a x v = adjointOne g (C a) (b.val a) x)
    (ξ : Cotangent M x) : SymbolOf P S ξ (contraction G g ξ) := by
  intro a hx u b hb φ h
  let w : V₁ := ⟨_,BundleConstruction.stable s _ h.1 u⟩
  refine ⟨w,rfl,?_⟩
  apply AlternatingMap.ext
  intro v
  rw [hs w a x hx]
  have hu := (((s _).mp u.property).1.1 a).1
  refine (adjoint_test (P.opened a) hx g (C a) _ hu h).trans ?_
  change -part (u.val a) x _ = -b.val ![sharp g x ξ]
  rw [← hb, alt1]
  rfl
end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

open scoped Matrix.Norms.Elementwise

lemma matrix_deriv_mem {c : ℝ → Mat r} {a : Mat r}
    (hc : ∀ t, c t ∈ G.lie) (hd : ∀ i j, HasDerivAt (fun t => c t i j) (a i j) 0) :
    a ∈ G.lie := by
  let F := (Matrix.ofLinearEquiv (m := Fin r) (n := Fin r) (α := ℂ) ℝ).toLinearMap.toContinuousLinearMap
  have e : HasDerivAt (fun t i j => c t i j) (fun i j => a i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hd i)
  have h : HasDerivAt c a 0 := F.hasFDerivAt.comp_hasDerivAt 0 e
  exact G.lie.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope_zero
    (Eventually.of_forall fun t => G.lie.smul_mem _ (G.lie.sub_mem (hc _) (hc _)))

lemma bracket_mem {a b : Mat r} (ha : a ∈ G.lie) (hb : b ∈ G.lie) :
    a * b - b * a ∈ G.lie := by
  obtain ⟨c,hc,mem,hd⟩ := (G.velocity b).mp hb
  have d : BundleConstruction.AtZero c b := hd
  have e : BundleConstruction.AtZero (fun t => (c t)ᴴ) bᴴ := by
    intro i j
    exact ⟨Complex.conjCLE.contDiff.comp (hd j i).1,
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd j i).2⟩
  have skew : bᴴ = -b := by
    apply eq_neg_of_add_eq_zero_left
    have h : BundleConstruction.AtZero (fun _ => (1:Mat r)) (bᴴ + b) := by
      have eq : (fun t => (c t)ᴴ * c t) = fun _ => 1 :=
        funext fun t => (G.unitary _ (mem t)).1
      simpa only [eq,hc,Matrix.conjTranspose_one,mul_one,one_mul] using e.mul d
    ext i j
    exact (h i j).2.unique (hasDerivAt_const _ _)
  have h := (e.mul (BundleConstruction.AtZero.const a)).mul d
  have h' : BundleConstruction.AtZero (fun t => (c t)ᴴ * a * c t) (a * b - b * a) := by
    simpa [hc,skew,sub_eq_add_neg,add_comm] using h
  exact matrix_deriv_mem (fun t => BundleConstruction.conjugate_mem ha (mem t)) fun i j => (h' i j).2

lemma diff_mem {f : M → Mat r} (s : S x f) (mem : ∀ᶠ y in 𝓝 x, f y ∈ G.lie)
    (v : Tangent M x) : diff f x v ∈ G.lie := by
  have sf := (BundleConstruction.matrixAt s).mdifferentiableAt (by simp)
  have eq : diff f x v = mvfderiv M.model f x v := by
    ext i j
    let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    change @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (L ∘ f) x v) = L (mvfderiv M.model f x v)
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt sf,mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  let : IsClosed (G.lie : Set (Mat r)) := G.lie.closed_of_finiteDimensional
  let Q := G.lie.mkQ.toContinuousLinearMap
  have zero : Q ∘ f =ᶠ[𝓝 x] fun _ => 0 :=
    mem.mono fun y hy => (Submodule.Quotient.mk_eq_zero _).mpr hy
  have e := zero.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, Mat r ⧸ G.lie))
  rw [mfderiv_comp x Q.differentiableAt.mdifferentiableAt sf,mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv,mfderiv_const] at e
  rw [eq]
  exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun e v)

variable {P : Principal M G} {C : M → Form M r 1}
  {U : Set M} {a b : M} {f : Form M r 0}

def covMat (A : Form M r 1) (s : M → Mat r) (X : TangentField M) (x : M) :=
  dir X s x + (ev A X x * s x - s x * ev A X x)

lemma covMat_mem (hC : PrincipalConnection P C) (hx : x ∈ P.patch a)
    {s : M → Mat r} (hs : S x s) (mem : ∀ᶠ y in 𝓝 x, s y ∈ G.lie) (X : TangentField M) :
    covMat (C a) s X x ∈ G.lie :=
  G.lie.add_mem (diff_mem hs mem _) (bracket_mem ((hC.1 a).2 x hx _) mem.self_of_nhds)

lemma covMat_smooth (hC : PrincipalConnection P C) (hx : x ∈ P.patch a)
    {s : M → Mat r} (hs : S x s) {X : TangentField M} (hX : ∀ᶠ y in 𝓝 x, VF y X) :
    S x (covMat (C a) s X) := by
  have e := evS (P.opened a) (hC.1 a).1 hx hX
  exact (hs.along hX.self_of_nhds).plus ((e.times hs).minus (hs.times e))

lemma covMat_change (hC : PrincipalConnection P C) (hx : x ∈ P.patch a ∩ P.patch b)
    {s t : M → Mat r} (hs : S x s) (ht : S x t)
    (h : ∀ᶠ y in 𝓝 x, t y = (P.t a b y)ᴴ * s y * P.t a b y) (X : TangentField M) :
    covMat (C b) t X x = (P.t a b x)ᴴ * covMat (C a) s X x * P.t a b x := by
  let u := P.t a b
  have o := (P.opened a).inter (P.opened b)
  have hu : FrameChange (P.patch a ∩ P.patch b) u :=
    ⟨P.smooth a b,fun y hy => G.unitary _ (P.group a b y hy)⟩
  have su := (gs o hx hu).self_of_nhds
  have eq : u * t =ᶠ[𝓝 x] s * u := by
    filter_upwards [o.mem_nhds hx,h] with y hy he
    change u y * t y = s y * u y
    rw [he, ← mul_assoc, ← mul_assoc,(hu.2 y hy).2,one_mul]
  have tx : u x * t x = s x * u x := eq.self_of_nhds
  have dt := dir_congr (X := X) eq
  rw [dir_mul su ht,dir_mul hs su] at dt
  have ab : u x * ev (C b) X x = ev (C a) X x * u x + dir X u x := by
    change u x * part (C b) x (X x) = _
    rw [hC.2 a b x hx]
    exact intertwine hx hu (C a) X
  have goal : u x * covMat (C b) t X x = covMat (C a) s X x * u x := by
    unfold covMat
    rw [mul_add,mul_sub,← mul_assoc,← mul_assoc,ab,tx,eq_sub_of_add_eq' dt,
      add_mul (ev (C a) X x * u x),mul_assoc (ev (C a) X x),tx,
      mul_assoc (s x) (u x),ab]
    noncomm_ring
  rw [mul_assoc,← goal,← mul_assoc,(hu.2 x hx).1,one_mul]

lemma val_smooth (op : IsOpen U) (hx : x ∈ U) (s : SmoothOnForm U f) : S x (val0 f) := by
  intro i j
  have e := (s U op (Set.Subset.refl _) Fin.elim0 (fun i => Fin.elim0 i) i j).contMDiffAt
    (op.mem_nhds hx)
  simp only [zero_eval] at e
  exact e

def gradLocal (A : Form M r 1) (s : M → Mat r) : Form M r 1 :=
  fun x => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
    { toFun := fun v => diff s x v + (part A x v * s x - s x * part A x v)
      map_add' := by
        intro v w
        have e : diff s x (v+w) = diff s x v + diff s x w := by
          ext i j
          exact map_add (mvfderiv M.model (fun y => s y i j) x) _ _
        change _ + (L A x (v+w) * s x - s x * L A x (v+w)) = _
        rw [e,map_add,add_mul,mul_add]
        change _ = diff s x v + (L A x v * s x - s x * L A x v) +
          (diff s x w + (L A x w * s x - s x * L A x w))
        abel
      map_smul' := by
        intro c v
        have e : diff s x (c • v) = c • diff s x v := by
          ext i j
          exact map_smul (mvfderiv M.model (fun y => s y i j) x) _ _
        change _ + (L A x (c • v) * s x - s x * L A x (c • v)) =
          c • (diff s x v + (L A x v * s x - s x * L A x v))
        rw [e,map_smul,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub] }

open Classical in
def normalize (P : Principal M G) {k : ℕ} (u : Loc M r k) : Loc M r k :=
  fun a y => if y ∈ P.patch a then u a y else 0

lemma normalized_mem {k : ℕ} {u : Loc M r k} (h : AdjointForm P u) :
    normalize P u ∈ forms P k := by
  refine ⟨⟨fun a => ⟨?_,?_⟩,?_⟩,?_⟩
  · intro W hw sub X hX i j
    apply ((h.1 a).1 W hw sub X hX i j).congr
    intro y hy
    simp [normalize,sub hy]
  · intro y hy v
    simp only [normalize,hy,↓reduceIte]
    exact (h.1 a).2 y hy v
  · intro a b y hy v
    simpa only [normalize,hy.1,hy.2,↓reduceIte] using h.2 a b y hy v
  · intro a y hy
    simp [normalize,hy]

lemma grad_mem (hC : PrincipalConnection P C) (u : forms P 0) :
    AdjointForm P (fun a => gradLocal (C a) (val0 (u.val a))) := by
  have hu := ((sections_forms P 0 _).mp u.property).1
  have sm (a y) (hy : y ∈ P.patch a) :=
    val_smooth (P.opened a) hy (hu.1 a).1
  refine ⟨fun a => ⟨?_,?_⟩,?_⟩
  · intro W hw sub X hX i j y hy
    have hX' : ∀ᶠ z in 𝓝 y, VF z (X 0) := by
      filter_upwards [hw.mem_nhds hy] with z hz
      exact (hX 0).contMDiffAt (hw.mem_nhds hz)
    exact (covMat_smooth hC (sub hy) (sm _ _ (sub hy)) hX' i j).contMDiffWithinAt
  · intro y hy v
    have mem : ∀ᶠ z in 𝓝 y, val0 (u.val a) z ∈ G.lie :=
      (eventually_mem_set.mpr ((P.opened a).mem_nhds hy)).mono fun z hz => (hu.1 a).2 _ hz _
    have e := covMat_mem hC hy (sm a y hy) mem (extend y (v 0))
    simp only [covMat,dir,ev,ext_self] at e
    exact e
  · intro a b y hy v
    have h := covMat_change hC hy (sm a y hy.1) (sm b y hy.2)
      ((eventually_mem_set.mpr (((P.opened a).inter (P.opened b)).mem_nhds hy)).mono fun z hz =>
        hu.2 a b z hz Fin.elim0) (extend y (v 0))
    simp only [covMat,dir,ev,ext_self] at h
    exact h

lemma covMat_add (A : Form M r 1) {s t : M → Mat r} (hs : S x s) (ht : S x t)
    (X : TangentField M) : covMat A (s+t) X x = covMat A s X x + covMat A t X x := by
  simp only [covMat, dir_add hs.md ht.md,Pi.add_apply,mul_add,add_mul]
  abel

lemma covMat_smul (A : Form M r 1) {s : M → Mat r} (hs : S x s)
    (c : ℝ) (X : TangentField M) : covMat A (c • s) X x = c • covMat A s X x := by
  have e : dir X (c • s) x = c • dir X s x := by
    have t := dir_smul (X := X) (b := fun _ => c) mdifferentiableAt_const hs.md
    rw [mvfderiv_const,zero_apply,zero_smul,add_zero] at t
    exact t
  simp only [covMat,e,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]

lemma sections_ext {k : ℕ} {u v : forms P k}
    (eq : ∀ a x, x ∈ P.patch a → ∀ w, u.val a x w = v.val a x w) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ P.patch a
  · exact AlternatingMap.ext (eq a x hx)
  · rw [u.property.2 a x hx,v.property.2 a x hx]

lemma diagonal_zero {k : ℕ} (u : forms P k) (h : ∀ x, u.val x x = 0) : u = 0 :=
  BundleConstruction.diag_injective (sections_forms P k) u 0 (fun x => Subtype.ext (h x))

def grad (hC : PrincipalConnection P C) : forms P 0 →ₗ[ℝ] forms P 1 where
  toFun u := ⟨_,normalized_mem (grad_mem hC u)⟩
  map_add' u w := by
    apply sections_ext
    intro a y hy v
    have h := covMat_add (C a) (val_smooth (P.opened a) hy (u.property.1.1 a).1)
      (val_smooth (P.opened a) hy (w.property.1.1 a).1) (extend y (v 0))
    simp only [covMat,dir,ev,ext_self] at h
    simp only [normalize,hy,↓reduceIte,Submodule.coe_add,Pi.add_apply,add_apply]
    exact h
  map_smul' c u := by
    apply sections_ext
    intro a y hy v
    have h := covMat_smul (C a) (val_smooth (P.opened a) hy (u.property.1.1 a).1)
      c (extend y (v 0))
    simp only [covMat,dir,ev,ext_self] at h
    simp only [normalize,hy,↓reduceIte,RingHom.id_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_apply]
    exact h

lemma grad_formula (hC : PrincipalConnection P C) (u : forms P 0)
    (a y : M) (hy : y ∈ P.patch a) (v : Fin 1 → Tangent M y) :
    (grad hC u).val a y v = dA (C a) (u.val a) y v := by
  have h := first_formula (x := y) (C a) (u.val a) (extend y (v 0))
  simp only [dir,ev,ext_self] at h
  have e : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim _ _)
  rw [e] at h
  simp only [grad,LinearMap.coe_mk,AddHom.coe_mk,normalize,hy,↓reduceIte]
  exact h.symm
end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

variable {P : Principal M G} {C : M → Form M r 1} {U : Set M}
    {A b : Form M r 1}

lemma smooth_plus (sa : SmoothOnForm U A) (sb : SmoothOnForm U b) :
    SmoothOnForm U (A+b) :=
  fun W hw sub X hX i j => (sa W hw sub X hX i j).add (sb W hw sub X hX i j)

lemma smooth_minus (sa : SmoothOnForm U A) (sb : SmoothOnForm U b) :
    SmoothOnForm U (A-b) :=
  fun W hw sub X hX i j => (sa W hw sub X hX i j).sub (sb W hw sub X hX i j)

/-- The coefficient of t in the quadratic curvature polynomial F(A + t b). -/
def curlLocal (op : IsOpen U) (sa : SmoothOnForm U A) (sb : SmoothOnForm U b) :
    Form M r 2 :=
  (2:ℝ)⁻¹ • (C601.F op (smooth_plus sa sb) - C601.F op (smooth_minus sa sb))

lemma curl_smooth (op : IsOpen U) (sa : SmoothOnForm U A) (sb : SmoothOnForm U b) :
    SmoothOnForm U (curlLocal op sa sb) := by
  intro W hw sub X hX i j
  have s := (Fs op (smooth_plus sa sb) W hw sub X hX i j).sub
    (Fs op (smooth_minus sa sb) W hw sub X hX i j)
  exact (contMDiffOn_const (c := (2:ℝ)⁻¹) (I := M.model) (I' := 𝓘(ℝ,ℝ))).smul s

lemma curl_formula (op : IsOpen U) (hx : x ∈ U) (sa : SmoothOnForm U A)
    (sb : SmoothOnForm U b) (v : Fin 2 → Tangent M x) :
    curlLocal op sa sb x v = dA A b x v := by
  change (2:ℝ)⁻¹ • (C601.F op (smooth_plus sa sb) x v -
    C601.F op (smooth_minus sa sb) x v) = _
  rw [Fe op _ hx,Fe op _ hx,Rext,Rext,second_formula]
  have ep (X : TangentField M) : ev (A+b) X = ev A X + ev b X := rfl
  have em (X : TangentField M) : ev (A-b) X = ev A X - ev b X := rfl
  simp only [ep,em,dir_add (evS op sa hx (extVF _)).md (evS op sb hx (extVF _)).md,
    dir_sub (evS op sa hx (extVF _)).md (evS op sb hx (extVF _)).md,Pi.add_apply,Pi.sub_apply]
  apply (inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [two_smul]
  noncomm_ring

lemma dA_covMat (A b : Form M r 1) (v : Fin 2 → Tangent M x) :
    dA A b x v = covMat A (ev b (extend x (v 1))) (extend x (v 0)) x -
      covMat A (ev b (extend x (v 0))) (extend x (v 1)) x := by
  rw [second_formula]
  unfold covMat
  abel

def curlFamily (hC : PrincipalConnection P C) (u : forms P 1) : Loc M r 2 :=
  fun a => curlLocal (P.opened a) (hC.1 a).1 (u.property.1.1 a).1

lemma curlFamily_mem (hC : PrincipalConnection P C) (u : forms P 1) :
    AdjointForm P (curlFamily hC u) := by
  have hu := ((sections_forms P 1 _).mp u.property).1
  refine ⟨fun a => ⟨curl_smooth _ _ _,?_⟩,?_⟩
  · intro y hy v
    have m (i j : Fin 2) : covMat (C a) (ev (u.val a) (extend y (v i)))
        (extend y (v j)) y ∈ G.lie := by
      apply covMat_mem hC hy (evS (P.opened a) (hu.1 a).1 hy (extVF _))
      filter_upwards [(P.opened a).mem_nhds hy] with z hz
      exact (hu.1 a).2 z hz _
    unfold curlFamily
    rw [curl_formula _ hy,dA_covMat]
    exact G.lie.sub_mem (m 1 0) (m 0 1)
  · intro a b y hy v
    have e (i j : Fin 2) :
        covMat (C b) (ev (u.val b) (extend y (v i))) (extend y (v j)) y =
        (P.t a b y)ᴴ * covMat (C a) (ev (u.val a) (extend y (v i))) (extend y (v j)) y *
          P.t a b y := by
      apply covMat_change hC hy (evS (P.opened a) (hu.1 a).1 hy.1 (extVF _))
        (evS (P.opened b) (hu.1 b).1 hy.2 (extVF _))
      filter_upwards [((P.opened a).inter (P.opened b)).mem_nhds hy] with z hz
      exact hu.2 a b z hz _
    unfold curlFamily
    rw [curl_formula _ hy.2,curl_formula _ hy.1,dA_covMat,dA_covMat,e,e,mul_sub,sub_mul]

lemma curlFamily_eq (hC : PrincipalConnection P C) (u : forms P 1) (a y : M)
    (hy : y ∈ P.patch a) (v : Fin 2 → Tangent M y) :
    curlFamily hC u a y v = dA (C a) (u.val a) y v := curl_formula _ hy _ _ v

def curl (hC : PrincipalConnection P C) : forms P 1 →ₗ[ℝ] forms P 2 where
  toFun u := ⟨_,normalized_mem (curlFamily_mem hC u)⟩
  map_add' u w := by
    apply sections_ext
    intro a y hy v
    have h (i j : Fin 2) := covMat_add (C a)
      (evS (P.opened a) (u.property.1.1 a).1 hy (extVF (v i)))
      (evS (P.opened a) (w.property.1.1 a).1 hy (extVF (v i))) (extend y (v j))
    simp only [normalize,hy,↓reduceIte,Submodule.coe_add,Pi.add_apply,add_apply,
      curlFamily_eq hC _ a y hy, dA_covMat]
    have e (X : TangentField M) :
        ev (u.val a + w.val a) X = ev (u.val a) X + ev (w.val a) X := rfl
    rw [e,e,h,h]
    abel
  map_smul' c u := by
    apply sections_ext
    intro a y hy v
    have h (i j : Fin 2) := covMat_smul (C a)
      (evS (P.opened a) (u.property.1.1 a).1 hy (extVF (v i))) c (extend y (v j))
    simp only [normalize,hy,↓reduceIte,RingHom.id_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_apply,curlFamily_eq hC _ a y hy,dA_covMat]
    have e (X : TangentField M) :
        ev (c • u.val a) X = c • ev (u.val a) X := rfl
    rw [e,e,h,h,smul_sub]

lemma curl_eq (hC : PrincipalConnection P C) (u : forms P 1) (a y : M)
    (hy : y ∈ P.patch a) (v : Fin 2 → Tangent M y) :
    (curl hC u).val a y v = dA (C a) (u.val a) y v := by
  simp only [curl,LinearMap.coe_mk,AddHom.coe_mk,normalize,hy,↓reduceIte]
  exact curlFamily_eq hC u _ _ hy v

lemma star_natural (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (L : Module.End ℝ (Mat r)) (z : FormAt x (Mat r) 2) :
    starTwo g o dim x r (L.compAlternatingMap z) =
      L.compAlternatingMap (starTwo g o dim x r z) := by
  apply Support.HodgeSquare.uniqueStar o (show 2+2=M.dim from dim.symm)
    _ (star_spec _ _ _ _)
  intro b hb
  rw [LinearMap.compAlternatingMap_apply,star_spec g o dim z b hb,map_smul]
  rfl

lemma star_transition (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    {u : Loc M r 2} (hu : AdjointForm P u) (a b x : M) (hx : x ∈ P.patch a ∩ P.patch b)
    (v : Fin 2 → Tangent M x) :
    starTwo g o dim x r (u b x) v =
      (P.t a b x)ᴴ * starTwo g o dim x r (u a x) v * P.t a b x := by
  have e : u b x = (BundleConstruction.conjMap (P.t a b x)).compAlternatingMap (u a x) :=
    AlternatingMap.ext (hu.2 a b x hx)
  rw [e,star_natural]
  rfl

open Support.HodgeSquare

lemma star_smooth_of_frames (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (frames : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ b : ∀ y : M, Frame M y,
      FrameOn M V b ∧ ∀ y ∈ V, orthonormal g y (b y))
    (sign : ∀ {V : Set M}, IsOpen V → ∀ {b : ∀ y : M, Frame M y},
      FrameOn M V b → ScalarOn M V (fun y => o.sign y (b y)))
    {z : Form M r 2} (hz : SmoothOnForm U z) :
    SmoothOnForm U (fun y => starTwo g o dim y r (z y)) := by
  intro W hw sub X hX i j x hx
  obtain ⟨V,hv,hxv,d,hd,onD⟩ := frames x
  have op := hw.inter hv
  have mem : W ∩ V ∈ 𝓝 x := op.mem_nhds ⟨hx,hxv⟩
  let Z := fun y => starTwo g o dim y r (z y)
  let comp := fun (t : Fin 2 → Fin M.dim) y => Z y (d y ∘ t) i j
  have coeff (t) : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (comp t) x := by
    by_cases inj : Function.Injective t
    · let last := fun u : Fin 2 => Fin.cast dim.symm (Fin.natAdd 2 u)
      have hil : Function.Injective last := by
        intro u v he
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : 2+u.val = 2+v.val))
      obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair last t hil inj
      let B := fun y => (d y).reindex σ.symm
      have smoothB : FrameOn M V B := by
        intro k
        simpa [B] using hd (σ k)
      let Y : Fin 2 → TangentField M := fun l y => B y (Fin.cast dim.symm (Fin.castAdd 2 l))
      have left := (hz (W ∩ V) op (fun _ hy => sub hy.1) Y
        (fun l => (smoothB _).mono Set.inter_subset_right) i j).contMDiffAt mem
      apply (((sign hv smoothB).contMDiffAt (hv.mem_nhds hxv)).smul left).congr_of_eventuallyEq
      filter_upwards [mem] with y hy
      have e : d y ∘ t = (fun l => B y (last l)) := by
        funext l
        simp [B,hσ]
      unfold comp Z
      rw [e,star_spec g o dim (z y) (B y) (reindexON (onD y hy.2) σ)]
      rfl
    · apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards with y
      unfold comp
      rw [(Z y).map_eq_zero_of_not_injective _ (fun h => inj h.of_comp)]
      rfl
  let weight := fun (t : Fin 2 → Fin M.dim) y => ∏ l, g.g y (d y (t l)) (X l y)
  have wt (t) : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (weight t) x := by
    have w (l : Fin 2) := (g.smooth _ op _ _ ((hd (t l)).mono Set.inter_subset_right)
      ((hX l).mono Set.inter_subset_left)).contMDiffAt mem
    simp only [weight,Fin.prod_univ_two]
    exact (w 0).smul (w 1)
  have sm : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => ∑ t, weight t y • comp t y) x :=
    ContMDiffAt.sum fun t _ => (wt t).smul (coeff t)
  apply ContMDiffAt.contMDiffWithinAt
  apply sm.congr_of_eventuallyEq
  filter_upwards [mem] with y hy
  change Z y (fun l => X l y) i j = _
  rw [expand (Z y) (d y),Matrix.sum_apply]
  simp only [coord (onD y hy.2)]
  rfl

def plusMap (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (starSmooth : ∀ {W : Set M} {z : Form M r 2}, SmoothOnForm W z →
      SmoothOnForm W (fun y => starTwo g o dim y r (z y))) :
    forms P 2 →ₗ[ℝ] plusForms P g o dim where
  toFun z := ⟨fun a x => project g o dim x r (z.val a x), by
    have hu := ((sections_forms P 2 _).mp z.property).1
    apply (sections_plus P g o dim _).mpr
    refine ⟨⟨fun a => ⟨?_,?_⟩,?_⟩,?_,?_⟩
    · intro W hw sub X hs i j
      have e := ((hu.1 a).1 W hw sub X hs i j).add (starSmooth (hu.1 a).1 W hw sub X hs i j)
      exact (contMDiffOn_const (c := (2:ℝ)⁻¹) (I := M.model) (I' := 𝓘(ℝ,ℝ))).smul e
    · intro y hy v
      exact (project_mem g o dim (G := G) (b := z.val a y) ((hu.1 a).2 y hy)).1 v
    · intro a b y hy v
      simp only [project,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
        smul_apply,add_apply,hu.2 a b y hy v,star_transition g o dim hu a b y hy v,
        mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
    · intro a y hy
      rw [z.property.2 a y hy,map_zero]
    · intro a y hy
      exact (project_mem g o dim (G := G) (b := z.val a y) ((hu.1 a).2 y hy)).2⟩
  map_add' u v := by
    apply Subtype.ext
    funext a y
    exact map_add (project g o dim y r) (u.val a y) (v.val a y)
  map_smul' c u := by
    apply Subtype.ext
    funext a y
    exact map_smul (project g o dim y r) c (u.val a y)

theorem plus_curl_formula (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (starSmooth : ∀ {W : Set M} {z : Form M r 2}, SmoothOnForm W z →
      SmoothOnForm W (fun y => starTwo g o dim y r (z y)))
    (hC : PrincipalConnection P C) (u : forms P 1) (a y : M) (hy : y ∈ P.patch a) :
    ∃ z m, Split g o dim y z (((plusMap P g o dim starSmooth).comp (curl hC) u).val a y) m ∧
      ∀ v, z v = dA (C a) (u.val a) y v :=
  ⟨(curl hC u).val a y,_,⟨_,star_spec g o dim _,rfl,rfl⟩,curl_eq hC u a y hy⟩
end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

open scoped Matrix.Norms.Elementwise
open TensorCalculus

variable {P : Principal M G} {C : M → Form M r 1} {U : Set M}
    {A b : Form M r 1} {X Y : TangentField M}

def covOne (g : RiemannianMetric M) (A b : Form M r 1) (x : M)
    (Y X : TangentField M) : Mat r :=
  covMat A (ev b Y) X x - L b x (nabla g X Y x)

lemma covOne_left (g : RiemannianMetric M) (A : Form M r 1) (op : IsOpen U)
    (hx : x ∈ U) (sb : SmoothOnForm U b) (hX : DF x X) :
    TensorialAt M.model (Geometry.Model M) (fun Y => covOne g A b x Y X) x where
  smul := by
    intro f Y hf hy
    have e : ev b (f • Y) = f • ev b Y := by funext y; simp [lev]
    unfold covOne covMat
    rw [e,dir_smul hf (evD op sb hx hy),nabla_leibniz g hf hX hy]
    rw [show Transport.Native.act X f x = mvfderiv M.model f x (X x) from rfl]
    simp only [Pi.smul_apply',lev,map_add,map_smul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add]
    abel
  add := by
    intro Y Z hy hz
    have e : ev b (Y+Z) = ev b Y + ev b Z := by funext y; simp [lev]
    unfold covOne covMat
    rw [e,dir_add (evD op sb hx hy) (evD op sb hx hz),nabla_add_right g hX hy hz]
    simp only [Pi.add_apply,map_add,mul_add,add_mul]
    abel

lemma covOne_right (g : RiemannianMetric M) (A b : Form M r 1) (hY : DF x Y) :
    TensorialAt M.model (Geometry.Model M) (covOne g A b x Y) x where
  smul := by
    intro f X hf hx
    unfold covOne covMat
    rw [dir_vsmul,nabla_smul_left g hf hx hY]
    simp only [lev,Pi.smul_apply',map_smul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add]
  add := by
    intro X Z hx hz
    unfold covOne covMat
    rw [dir_vadd,nabla_add_left g hx hz hY]
    simp only [lev,Pi.add_apply,map_add,mul_add,add_mul]
    abel

variable (g : RiemannianMetric M) (A : Form M r 1)
def covOneTensor (op : IsOpen U) (sb : SmoothOnForm U b) (hx : x ∈ U) :=
  TensorialAt.mkHom₂ (covOne g A b x) x
    (fun _ hX => covOne_left g A op hx sb hX) (fun _ hY => covOne_right g A b hY)

lemma covOne_apply (op : IsOpen U) (sb : SmoothOnForm U b) (hx : x ∈ U)
    (hY : DF x Y) (hX : DF x X) :
    covOneTensor g A op sb hx (Y x) (X x) = covOne g A b x Y X :=
  TensorialAt.mkHom₂_apply _ _ hY hX


lemma covOne_smooth (hC : PrincipalConnection P C) (a : M) (u : forms P 1)
    (op : IsOpen U) (sub : U ⊆ P.patch a) (hy : VectorFieldOn M U Y)
    (hx : VectorFieldOn M U X) :
    SmoothMatrix U (fun z => covOne g (C a) (u.val a) z Y X) := by
  intro i j z hz
  have vf {Z : TangentField M} (h : VectorFieldOn M U Z) : ∀ᶠ w in 𝓝 z, VF w Z := by
    filter_upwards [op.mem_nhds hz] with w hw
    exact h.contMDiffAt (op.mem_nhds hw)
  have s {Z : TangentField M} (h : VectorFieldOn M U Z) :=
    evS (P.opened a) (u.property.1.1 a).1 (sub hz) (vf h)
  exact (((covMat_smooth hC (sub hz) (s hy) (vf hx)).minus
    (s (nabla_smooth g op hx hy))) i j).contMDiffWithinAt

open Classical in
def coordCov (op : IsOpen U) (sb : SmoothOnForm U b) (i j : Fin r) (l : ℂ →L[ℝ] ℝ) :
    BilinearField M := fun y =>
  if hy : y ∈ U then
    let T := covOneTensor g A op sb hy
    let R := l.toLinearMap.comp (Matrix.entryLinearMap ℝ ℂ i j)
    { toFun := fun v => R.comp (T v).toLinearMap
      map_add' := by
        intro v w
        ext t
        simp
      map_smul' := by
        intro c v
        ext t
        simp }
  else 0

lemma coordCov_eq (op : IsOpen U) (sb : SmoothOnForm U b) (i j : Fin r) (l : ℂ →L[ℝ] ℝ)
    (hx : x ∈ U) (hY : DF x Y) (hX : DF x X) :
    coordCov g A op sb i j l x (Y x) (X x) = l (covOne g A b x Y X i j) := by
  rw [coordCov,dite_eq_left hx]
  change l (covOneTensor g A op sb hx (Y x) (X x) i j) = _
  rw [covOne_apply g A op sb hx hY hX]

lemma adjoint_trace (op : IsOpen U) (sb : SmoothOnForm U b) (i j : Fin r) (l : ℂ →L[ℝ] ℝ)
    (hx : x ∈ U) :
    l (adjointOne g A b x i j) = -TensorCalculus.contraction g (coordCov g A op sb i j l) x := by
  simp only [adjointOne,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,map_neg,map_sum,
    map_smul,smul_eq_mul,TensorCalculus.contraction,traceMetric]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have e := coordCov_eq g A op sb i j l hx (extDF (basis x p)) (extDF (basis x q))
  simp only [covOne,covMat,ev,nabla,dir,ext_self] at e ⊢
  rw [e]
  rfl

lemma adjoint_smooth (hC : PrincipalConnection P C) (a : M) (u : forms P 1) :
    SmoothMatrix (P.patch a) (adjointOne g (C a) (u.val a)) := by
  intro i j
  have h (l : ℂ →L[ℝ] ℝ) : ScalarOn M (P.patch a)
      (fun y => l (adjointOne g (C a) (u.val a) y i j)) := by
    have op := P.opened a
    have sb := (u.property.1.1 a).1
    have s : bilinearOn (P.patch a) (coordCov g (C a) op sb i j l) := by
      intro W hw sub Y X hy hx
      have sm := covOne_smooth g hC a u hw sub hy hx i j
      intro y hyy
      apply ContMDiffAt.contMDiffWithinAt
      apply (l.contDiff.contDiffAt.comp_contMDiffAt (sm.contMDiffAt
        (hw.mem_nhds hyy))).congr_of_eventuallyEq
      filter_upwards [hw.mem_nhds hyy] with z hz
      exact coordCov_eq g (C a) op sb i j l (sub hz)
        ((hy.contMDiffAt (hw.mem_nhds hz)).mdifferentiableAt (by simp))
        ((hx.contMDiffAt (hw.mem_nhds hz)).mdifferentiableAt (by simp))
    exact (contraction_smooth g _ op s).neg.congr fun y hy =>
      adjoint_trace g (C a) op sb i j l hy
  intro y hy
  have m (l : ℂ →L[ℝ] ℝ) := Complex.ofRealCLM.contDiff.contDiffAt.comp_contMDiffAt
    ((h l).contMDiffAt ((P.opened a).mem_nhds hy))
  have t := (m Complex.reCLM).add ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contDiff.contDiffAt.comp_contMDiffAt
    (m Complex.imCLM))
  apply ContMDiffAt.contMDiffWithinAt
  apply t.congr_of_eventuallyEq
  filter_upwards with z
  exact (by simpa [mul_comm] using (Complex.re_add_im (adjointOne g (C a) (u.val a) z i j)).symm)

def negativeTrace (x : M) (B : TangentField M → TangentField M → Mat r) : Mat r :=
  Neg.neg (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    B (extend x (basis x i)) (extend x (basis x j)))

lemma adjoint_eq_trace (b : Form M r 1) (x : M) :
    adjointOne g A b x = negativeTrace g x (covOne g A b x) := by
  simp only [adjointOne,negativeTrace,covOne,covMat,ev,dir,nabla,ext_self]
  rfl

def adjFamily (C : M → Form M r 1) (u : forms P 1) : Loc M r 0 := fun a y =>
  AlternatingMap.constOfIsEmpty ℝ _ _ (adjointOne g (C a) (u.val a) y)

lemma adjFamily_mem (hC : PrincipalConnection P C) (u : forms P 1) :
    AdjointForm P (adjFamily g C u) := by
  have hu := ((sections_forms P 1 _).mp u.property).1
  refine ⟨fun a => ⟨?_,?_⟩,?_⟩
  · intro W _ sub _ _ i j
    exact (adjoint_smooth g hC a u i j).mono sub
  · intro y hy _
    change adjointOne g (C a) (u.val a) y ∈ G.lie
    rw [adjoint_eq_trace]
    apply G.lie.neg_mem
    apply G.lie.sum_mem
    intro i _
    apply G.lie.sum_mem
    intro j _
    apply G.lie.smul_mem
    apply G.lie.sub_mem
    · apply covMat_mem hC hy (evS (P.opened a) (hu.1 a).1 hy (extVF _))
      filter_upwards [(P.opened a).mem_nhds hy] with z hz
      exact (hu.1 a).2 z hz _
    · exact (hu.1 a).2 y hy _
  · intro a b y hy _
    let D := BundleConstruction.conjMap (P.t a b y)
    change adjointOne g (C b) (u.val b) y = D (adjointOne g (C a) (u.val a) y)
    rw [adjoint_eq_trace,adjoint_eq_trace]
    simp only [negativeTrace,map_neg,map_sum,map_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold covOne
    rw [map_sub D]
    congr 1
    · apply covMat_change hC hy (evS (P.opened a) (hu.1 a).1 hy.1 (extVF _))
        (evS (P.opened b) (hu.1 b).1 hy.2 (extVF _))
      filter_upwards [((P.opened a).inter (P.opened b)).mem_nhds hy] with z hz
      exact hu.2 a b z hz _
    · exact hu.2 a b y hy _

lemma adjoint_add {w : Form M r 1} (op : IsOpen U) (hx : x ∈ U)
    (sb : SmoothOnForm U b) (sw : SmoothOnForm U w) :
    adjointOne g A (b+w) x = adjointOne g A b x + adjointOne g A w x := by
  have e (v : Tangent M x) (X : TangentField M) :
      covOne g A (b+w) x (extend x v) X =
      covOne g A b x (extend x v) X + covOne g A w x (extend x v) X := by
    unfold covOne
    rw [show ev (b+w) (extend x v) = ev b (extend x v) + ev w (extend x v) from rfl,
      covMat_add A (evS op sb hx (extVF _)) (evS op sw hx (extVF _))]
    have l (p) : L (b+w) x p = L b x p + L w x p := rfl
    rw [l]
    abel
  simp only [adjoint_eq_trace,negativeTrace,e,smul_add,Finset.sum_add_distrib,neg_add]

lemma adjoint_smul (op : IsOpen U) (hx : x ∈ U) (sb : SmoothOnForm U b) (c : ℝ) :
    adjointOne g A (c • b) x = c • adjointOne g A b x := by
  have e (v : Tangent M x) (X : TangentField M) :
      covOne g A (c • b) x (extend x v) X = c • covOne g A b x (extend x v) X := by
    unfold covOne
    rw [show ev (c • b) (extend x v) = c • ev b (extend x v) from rfl,
      covMat_smul A (evS op sb hx (extVF _)),smul_sub]
    rfl
  simp only [adjoint_eq_trace,negativeTrace,e,smul_neg,Finset.smul_sum,smul_smul,mul_comm]

def codiff (hC : PrincipalConnection P C) : forms P 1 →ₗ[ℝ] forms P 0 where
  toFun u := ⟨_,normalized_mem (adjFamily_mem g hC u)⟩
  map_add' u w := by
    apply sections_ext
    intro a y hy v
    simp only [normalize,hy,↓reduceIte,Submodule.coe_add,Pi.add_apply,add_apply]
    exact adjoint_add g (C a) (P.opened a) hy (u.property.1.1 a).1 (w.property.1.1 a).1
  map_smul' c u := by
    apply sections_ext
    intro a y hy v
    simp only [normalize,hy,↓reduceIte,RingHom.id_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_apply]
    exact adjoint_smul g (C a) (P.opened a) hy (u.property.1.1 a).1 c

lemma codiff_formula (hC : PrincipalConnection P C) (u : forms P 1)
    (a y : M) (hy : y ∈ P.patch a) (v : Fin 0 → Tangent M y) :
    (codiff g hC u).val a y v = adjointOne g (C a) (u.val a) y := by
  simp only [codiff,LinearMap.coe_mk,AddHom.coe_mk,normalize,hy,↓reduceIte]
  rfl
end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

variable {P : Principal M G} {C : M → Form M r 1}

theorem exists_test (hc : Closed M) (x : M) (ξ : Cotangent M x) : ∃ φ, Test ξ φ := by
  obtain ⟨f,hs,hz,hd⟩ := Support.phases hc x ξ
  refine ⟨Complex.imCLM ∘ f,?_,by simp [hz],?_⟩
  · exact fun y _ => (Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt
      (hs.contMDiffAt univ_mem)).contMDiffWithinAt
  · intro v
    have hf := (hs.contMDiffAt (x := x) univ_mem).mdifferentiableAt (by simp)
    unfold Geometry.d
    rw [mfderiv_comp x Complex.imCLM.differentiableAt.mdifferentiableAt hf,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x v)).im = _
    rw [hd]
    simp

def dPlus (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (hC : PrincipalConnection P C) : forms P 1 →ₗ[ℝ] plusForms P g o dim :=
  (plusMap P g o dim (star_smooth_of_frames g o dim (Support.HodgeAdjoint.localFrameON g)
    (Support.HodgeAdjoint.signSmooth o))).comp (curl hC)

lemma dPlus_formula (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (hC : PrincipalConnection P C) (u : forms P 1) (a y : M) (hy : y ∈ P.patch a) :
    ∃ z m, Split g o dim y z ((dPlus g o dim hC u).val a y) m ∧
      ∀ v, z v = dA (C a) (u.val a) y v :=
  plus_curl_formula g o dim (star_smooth_of_frames g o dim (Support.HodgeAdjoint.localFrameON g)
    (Support.HodgeAdjoint.signSmooth o)) hC u a y hy

theorem dPlus_grad (asd : AntiSelfDual P g o dim C) (u : forms P 0) :
    dPlus g o dim asd.1 (grad asd.1 u) = 0 :=
  complex_property asd (sections_forms P 0) (sections_plus P g o dim)
    (grad_formula asd.1) (dPlus_formula g o dim asd.1) u

theorem all_symbols (hc : Closed M) (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (hC : PrincipalConnection P C) {S : forms P 1 →ₗ[ℝ] forms P 0}
    (hs : ∀ b a x, x ∈ P.patch a → ∀ v, (S b).val a x v = adjointOne g (C a) (b.val a) x) :
    Symbols P g o dim (grad hC) (dPlus g o dim hC) S :=
  symbols_of_real (sections_forms P 0) (sections_forms P 1)
    (grad_formula hC) (dPlus_formula g o dim hC) (fun x η _ => exists_test hc x η)
    (fun _ η _ => symbol_adjoint (sections_forms P 1) hs η)
    (fun _ _ hn => combined_bijective G g o dim hn)

/-- All the phase tests and exact symbols of the global operators. -/
theorem elliptic_symbols (hc : Closed M) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (hC : PrincipalConnection P C) :
    Symbols P g o dim (grad hC) (dPlus g o dim hC) (codiff g hC) :=
  all_symbols hc g o dim hC (codiff_formula g hC)

end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
open scoped CompactlySupported Matrix.Norms.Elementwise
open Transport TensorCalculus

open MeasureTheory

lemma ibp_general (hc : Closed M) (g : RiemannianMetric M) (P : ChartPartition M)
    (Y : TangentField M) (hy : VectorFieldOn M Set.univ Y)
    (f h : M → ℝ) (hh : Continuous h)
    (he : ∀ y, f y = h y + Geometry.divergence g Y y) :
    Gauge.integral g P f = Gauge.integral g P h := by
  let : CompactSpace M := hc.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let X : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field Y, fun y => (smooth_genome isOpen_univ Y).mp hy y (mem_univ _)⟩
  have eq := Support.Integration.divergenceComparison M g (metric g) (pairing_eq g)
    (connection g) X Y (fun _ v => pointDerivative_eq g isOpen_univ hy (mem_univ _) v)
  obtain ⟨D,hd,hzero⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless
    (metric g) (connection g) (isLeviCivita g) ((Support.Integration.boundary_eq M).trans hc.2)
    X (isClosed_closure.isCompact)
  let H : C_c(M, ℝ) := ⟨⟨h,hh⟩,HasCompactSupport.of_compactSpace _⟩
  have hf : f = ⇑(H+D) := funext fun y => (he y).trans (by rw [← eq,← hd]; rfl)
  have comp (u : C_c(M,ℝ)) :
      Gauge.integral g P u = P202.VolumeData.integral (metric g) u :=
    (Support.Integration.volumeComparison M g (metric g) (pairing_eq g) P u).symm
  rw [hf,comp,show h = ⇑H from rfl,comp]
  obtain ⟨μ,_,hfin,e,_⟩ := P202.Geometry.RiemannianVolume.measure_chart_exists (metric g)
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have hi (u : C_c(M,ℝ)) : Integrable u μ :=
    u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  rw [← e,← e]
  change (∫ y, H y + D y ∂μ) = _
  rw [integral_add (hi H) (hi D),e D,hzero,add_zero]


def pairingCLM (G : StructureGroup r) : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner).toContinuousLinearMap

lemma matrix_d {f : M → Mat r} (s : S x f) (v : Tangent M x) :
    mvfderiv M.model f x v = diff f x v := by
  have sf := (BundleConstruction.matrixAt s).mdifferentiableAt (by simp)
  ext i j
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  change L (mvfderiv M.model f x v) = @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (L ∘ f) x v)
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt sf,mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

lemma pairing_smooth (G : StructureGroup r) {f h : M → Mat r} (s : S x f) (t : S x h) :
    ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun y => G.inner (f y) (h y)) x :=
  ((pairingCLM G).contDiff.contDiffAt.comp_contMDiffAt (BundleConstruction.matrixAt s)).clm_apply
    (BundleConstruction.matrixAt t)

lemma pairing_d (G : StructureGroup r) {f h : M → Mat r} (s : S x f) (t : S x h)
    (v : Tangent M x) :
    Geometry.d (fun y => G.inner (f y) (h y)) x v =
      G.inner (f x) (diff h x v) + G.inner (diff f x v) (h x) := by
  have sf := (BundleConstruction.matrixAt s).mdifferentiableAt (by simp)
  have sh := (BundleConstruction.matrixAt t).mdifferentiableAt (by simp)
  let F := fun p : Mat r × Mat r => pairingCLM G p.1 p.2
  let k := fun y => (f y,h y)
  have dF := (pairingCLM G).hasFDerivAt_of_bilinear (x := k x) hasFDerivAt_fst hasFDerivAt_snd
  change @id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (F ∘ k) x v) = _
  rw [mfderiv_comp x dF.differentiableAt.mdifferentiableAt (sf.prodMk_space sh),
    mfderiv_eq_fderiv,dF.fderiv,← matrix_d s,← matrix_d t]
  have ek : mfderiv M.model 𝓘(ℝ, Mat r × Mat r) k x v =
      (mvfderiv M.model f x v,mvfderiv M.model h x v) := by
    apply Prod.ext
    · have e := mfderiv_comp x (ContinuousLinearMap.fst ℝ (Mat r) (Mat r)).differentiableAt.mdifferentiableAt
        (sf.prodMk_space sh)
      rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at e
      exact (DFunLike.congr_fun e v).symm
    · have e := mfderiv_comp x (ContinuousLinearMap.snd ℝ (Mat r) (Mat r)).differentiableAt.mdifferentiableAt
        (sf.prodMk_space sh)
      rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at e
      exact (DFunLike.congr_fun e v).symm
  change G.inner (f x) (mfderiv M.model 𝓘(ℝ,Mat r × Mat r) k x v).2 +
    G.inner (mfderiv M.model 𝓘(ℝ,Mat r × Mat r) k x v).1 (h x) = _
  rw [ek]

lemma BundleConstruction.AtZero.deriv {c : ℝ → Mat r} {a : Mat r} (hc : BundleConstruction.AtZero c a) : HasDerivAt c a 0 := by
  let F := (Matrix.ofLinearEquiv (m := Fin r) (n := Fin r) (α := ℂ) ℝ).toLinearMap.toContinuousLinearMap
  have e : HasDerivAt (fun t i j => c t i j) (fun i j => a i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hc i j).2
  exact F.hasFDerivAt.comp_hasDerivAt 0 e

lemma infinitesimal {a u v : Mat r} (ha : a ∈ G.lie) (hu : u ∈ G.lie) (hv : v ∈ G.lie) :
    G.inner u (a*v - v*a) + G.inner (a*u - u*a) v = 0 := by
  obtain ⟨c,hc,mem,hd⟩ := (G.velocity a).mp ha
  have d : BundleConstruction.AtZero c a := hd
  have e : BundleConstruction.AtZero (fun t => (c t)ᴴ) aᴴ :=
    fun i j => ⟨Complex.conjCLE.contDiff.comp (hd j i).1,
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd j i).2⟩
  have skew : aᴴ = -a := by
    apply eq_neg_of_add_eq_zero_left
    have eq : (fun t => (c t)ᴴ * c t) = fun _ => 1 :=
      funext fun t => (G.unitary _ (mem t)).1
    have h : BundleConstruction.AtZero (fun _ => (1:Mat r)) (aᴴ + a) := by
      simpa only [eq,hc,Matrix.conjTranspose_one,mul_one,one_mul] using e.mul d
    exact h.deriv.unique (hasDerivAt_const _ _)
  let path := fun w : Mat r => fun t => (c t)ᴴ * w * c t
  have der (w : Mat r) : HasDerivAt (path w) (-(a*w - w*a)) 0 := by
    simpa [hc,skew,path,sub_eq_add_neg,add_comm] using ((e.mul (BundleConstruction.AtZero.const w)).mul d).deriv
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pairingCLM G)
    (fun _ => der u) (fun _ => der v)
  have eq : (fun t => pairingCLM G (path u t) (path v t)) = fun _ => G.inner u v :=
    funext fun t => G.invariant _ (mem t) _ hu _ hv
  rw [eq] at h
  have hz := h.unique (hasDerivAt_const _ _)
  change G.inner (path u 0) (-(a*v - v*a)) + G.inner (-(a*u - u*a)) (path v 0) = 0 at hz
  simp only [path,hc,Matrix.conjTranspose_one,one_mul,mul_one,map_neg,LinearMap.neg_apply] at hz
  exact neg_eq_zero.mp ((neg_add _ _).trans hz)

lemma cov_pairing {f h : M → Mat r} (s : S x f) (t : S x h)
    (u : f x ∈ G.lie) (v : h x ∈ G.lie) (A : Form M r 1) (X : TangentField M)
    (a : ev A X x ∈ G.lie) :
    Geometry.d (fun y => G.inner (f y) (h y)) x (X x) =
      G.inner (f x) (covMat A h X x) + G.inner (covMat A f X x) (h x) := by
  simp only [pairing_d G s t,covMat,dir,map_add,LinearMap.add_apply]
  linarith only [infinitesimal a u v]

variable {P : Principal M G} {C : M → Form M r 1}

lemma val0_change (u : forms P 0) (a y : M) (hy : y ∈ P.patch a) :
    val0 (u.val y) y = (P.t a y y)ᴴ * val0 (u.val a) y * P.t a y y :=
  u.property.1.2 a y y ⟨hy,P.covers y⟩ Fin.elim0

def flux (u : forms P 0) (b : forms P 1) : OneForm M :=
  fun y => (G.inner (val0 (u.val y) y)).comp (L (b.val y) y)

lemma flux_eq (u : forms P 0) (b : forms P 1) (a y : M) (hy : y ∈ P.patch a)
    (Y : TangentField M) :
    flux u b y (Y y) = G.inner (val0 (u.val a) y) (ev (b.val a) Y y) := by
  change G.inner (val0 (u.val y) y) (b.val y y (fun _ => Y y)) = _
  rw [val0_change u a y hy,b.property.1.2 a y y ⟨hy,P.covers y⟩]
  exact G.invariant _ (P.group a y y ⟨hy,P.covers y⟩) _
    ((u.property.1.1 a).2 y hy _) _ ((b.property.1.1 a).2 y hy _)

lemma flux_smooth (u : forms P 0) (b : forms P 1) :
    CovectorFieldOn M Set.univ (flux u b) := by
  intro W hw _ Y hY y hy
  have h : ∀ᶠ z in 𝓝 y, VF z Y := by
    filter_upwards [hw.mem_nhds hy] with z hz
    exact hY.contMDiffAt (hw.mem_nhds hz)
  apply ContMDiffAt.contMDiffWithinAt
  apply (pairing_smooth G (val_smooth (P.opened y) (P.covers y) (u.property.1.1 y).1)
    (evS (P.opened y) (b.property.1.1 y).1 (P.covers y) h)).congr_of_eventuallyEq
  filter_upwards [(P.opened y).mem_nhds (P.covers y)] with z hz
  exact flux_eq u b y z hz Y

lemma pair0_eq (g : RiemannianMetric M) (u w : Form M r 0) (x : M) :
    formPair g (fun a b => G.inner a b) u w x = G.inner (val0 u x) (val0 w x) := by
  simp [formPair,zero_eval]

lemma pair0_smooth (g : RiemannianMetric M) (u w : forms P 0) :
    ScalarOn M Set.univ (fun y => formPair g (fun a b => G.inner a b) (u.val y) (w.val y) y) := by
  intro y _
  apply ContMDiffAt.contMDiffWithinAt
  apply (pairing_smooth G (val_smooth (P.opened y) (P.covers y) (u.property.1.1 y).1)
    (val_smooth (P.opened y) (P.covers y) (w.property.1.1 y).1)).congr_of_eventuallyEq
  filter_upwards [(P.opened y).mem_nhds (P.covers y)] with z hz
  rw [pair0_eq,val0_change u y z hz,val0_change w y z hz]
  exact G.invariant _ (P.group y z z ⟨hz,P.covers z⟩) _
    ((u.property.1.1 y).2 z hz _) _ ((w.property.1.1 y).2 z hz _)

lemma pair1_eq (G : StructureGroup r) (g : RiemannianMetric M) (u w : Form M r 1) (x : M) :
    formPair g (fun a b => G.inner a b) u w x =
      traceMetric g x (fun v z => G.inner (part u x v) (part w x z)) := by
  have eq (f : (Fin 1 → Fin M.dim) → ℝ) : ∑ i, f i = ∑ i, f (fun _ => i) :=
    (Equiv.funUnique (Fin 1) (Fin M.dim)).symm.sum_comp f |>.symm
  simp only [formPair,Nat.factorial_one,Nat.cast_one,inv_one,one_mul,Fin.prod_univ_one]
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq]
  rfl

lemma flux_derivative (g : RiemannianMetric M) (hC : PrincipalConnection P C)
    (u : forms P 0) (b : forms P 1) (x : M) (v w : Tangent M x) :
    g.g x (leviCivita g (raised g (flux u b)) x v) w =
    G.inner (val0 (u.val x) x) (covOne g (C x) (b.val x) x (extend x w) (extend x v)) +
      G.inner (part ((grad hC u).val x) x v) (part (b.val x) x w) := by
  let X := extend x v
  let Y := extend x w
  have eq : (fun y => flux u b y (Y y)) =ᶠ[𝓝 x]
      fun y => G.inner (val0 (u.val x) y) (ev (b.val x) Y y) := by
    filter_upwards [(P.opened x).mem_nhds (P.covers x)] with z hz
    exact flux_eq u b x z hz Y
  have e := covectorD_eval g (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (show CovectorFieldOn M (extChartAt M.model x).source (flux u b) from
      fun W hw _ => flux_smooth u b W hw (subset_univ _))
    (Native.extend_smooth x v) (Native.extend_smooth x w)
  have t := cov_pairing (val_smooth (P.opened x) (P.covers x) (u.property.1.1 x).1)
    (evS (P.opened x) (b.property.1.1 x).1 (P.covers x) (extVF w))
    (G := G) ((u.property.1.1 x).2 x (P.covers x) _) ((b.property.1.1 x).2 x (P.covers x) _)
    (C x) X ((hC.1 x).2 x (P.covers x) _)
  have dgrad : part ((grad hC u).val x) x (X x) = covMat (C x) (val0 (u.val x)) X x :=
    (grad_formula hC u x x (P.covers x) _).trans (first_formula _ _ X)
  unfold covectorD dualD at e
  rw [d_congr eq, t,← dgrad] at e
  unfold covOne
  simp only [X,flux,nabla,ext_self,ev,LinearMap.comp_apply] at e ⊢
  rw [map_sub]
  unfold L at e ⊢
  change _ = _ - _ + _
  rw [e]
  abel

lemma grad_pointwise (g : RiemannianMetric M) (hC : PrincipalConnection P C) (u : forms P 0) (b : forms P 1) (y : M) :
    formPair g (fun a b => G.inner a b) ((grad hC u).val y) (b.val y) y =
    formPair g (fun a b => G.inner a b) (u.val y) ((codiff g hC b).val y) y +
      Geometry.divergence g (raised g (flux u b)) y := by
  have eq : val0 ((codiff g hC b).val y) y = adjointOne g (C y) (b.val y) y :=
    codiff_formula g hC b y y (P.covers y) _
  rw [pair0_eq,eq,adjoint_eq_trace,pair1_eq,Geometry.divergence,
    ← trace_swap g (x := y) (fun v w => g.g y (leviCivita g (raised g (flux u b)) y v) w),
    ← trace_swap g (x := y) (fun v w => G.inner (part ((grad hC u).val y) y v) (part (b.val y) y w))]
  simp only [negativeTrace,traceMetric,flux_derivative g hC u b,map_neg,map_sum,map_smul,
    smul_eq_mul,mul_add,Finset.sum_add_distrib]
  abel

theorem grad_adjoint (hc : Closed M) (g : RiemannianMetric M)
    (hC : PrincipalConnection P C) (R : ChartPartition M) (u : forms P 0) (b : forms P 1) :
    pair g G R (grad hC u).val b.val = pair g G R u.val (codiff g hC b).val := by
  apply ibp_general hc g R (raised g (flux u b))
    (raised_smooth g isOpen_univ (flux_smooth u b))
  · exact contMDiffOn_univ.mp (pair0_smooth g u (codiff g hC b)) |>.continuous
  exact grad_pointwise g hC u b
end IndexGeometry.GEO12.ASD
noncomputable section
open scoped Manifold ContDiff Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r} {ξ : Cotangent M x}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

open Operators

/-- Transport the harmonic representative clause of C02.02 along the
real and imaginary decomposition of the section space. -/
theorem transport_representatives {V : Type} [AddCommGroup V] [Module ℝ V]
    (Z R H : Submodule ℝ V) (hz : H ≤ Z)
    {n : ℕ} (C : FirstOrderComplex M ℂ n) (A : C.Adjoints) (i : Fin n)
    (e : (V × V) ≃+ (C.B i).sections)
    (scale : ∀ (c : ℝ) z, e (c • z) = (c:ℂ) • e z)
    (cyc : ∀ z, e z ∈ C.cycles i ↔ z.1 ∈ Z ∧ z.2 ∈ Z)
    (ran : ∀ z, e z ∈ LinearMap.range (block C.d (prev i) i) ↔ z.1 ∈ R ∧ z.2 ∈ R)
    (harm : ∀ z, e z ∈ C.harmonic A i ↔ z.1 ∈ H ∧ z.2 ∈ H)
    (fin : FiniteDimensional ℂ (C.harmonic A i))
    (rep : ∀ f ∈ C.cycles i, ∃! h, h ∈ C.harmonic A i ∧
        f - h ∈ LinearMap.range (block C.d (prev i) i)) : Descent Z R H := by
  have hr : R ≤ Z := by
    intro v hv
    obtain ⟨u,hu⟩ := (ran (v,0)).mpr ⟨hv,R.zero_mem⟩
    have h : e (v,0) ∈ C.cycles i := by
      rw [← hu]
      exact DFunLike.congr_fun (C.square i) u
    exact ((cyc _).mp h).1
  let j := fun z : H × H => (z.1.val,z.2.val)
  have inj : Function.Injective j := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  apply descend hz hr
  · let := fin
    let := Module.restrictScalars ℝ ℂ ↥(C.harmonic A i)
    let := IsScalarTower.restrictScalars ℝ ℂ ↥(C.harmonic A i)
    let L : (H × H) →ₗ[ℝ] C.harmonic A i :=
      { toFun := fun z => ⟨e (j z),(harm _).mpr ⟨z.1.property,z.2.property⟩⟩
        map_add' := fun a b => Subtype.ext (map_add e (j a) (j b))
        map_smul' := fun c a => Subtype.ext (scale c (j a)) }
    have hi : Function.Injective L := by
      intro x y h
      exact inj (e.injective (congrArg (fun z : C.harmonic A i => z.val) h))
    exact @FiniteDimensional.of_injective ℝ (↥H × ↥H) _ _ _ ↥(C.harmonic A i) _ _ L hi
      (FiniteDimensional.trans ℝ ℂ ↥(C.harmonic A i))
  · intro z hz₁ hz₂
    obtain ⟨w,⟨hw,he⟩,uniq⟩ := rep (e z) ((cyc _).mpr ⟨hz₁,hz₂⟩)
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective w
    obtain ⟨ha,hb⟩ := (harm _).mp hw
    refine ⟨(⟨a,ha⟩,⟨b,hb⟩),?_,?_⟩
    · exact (ran (z - (a,b))).mp (by rw [map_sub]; exact he)
    · intro k hk
      apply inj
      apply e.injective
      apply uniq
      refine ⟨(harm _).mpr ⟨k.1.property,k.2.property⟩,?_⟩
      rw [← map_sub]
      exact (ran _).mpr hk
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601 TensorCalculus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
    {P : Principal M G} {C : M → Form M r 1}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {U : Set M} {A b : Form M r 1} {z : Form M r 2} {X Y W : TangentField M}

def insertTwo (z : Form M r 2) (Y : TangentField M) : Form M r 1 :=
  fun y => (z y).curryLeft (Y y)

lemma insert_eval (z : Form M r 2) (Y : TangentField M) (x : M) (v : Tangent M x) :
    L (insertTwo z Y) x v = z x ![Y x,v] := by
  change z x (Matrix.vecCons (Y x) (fun _ => v)) = _
  congr 1; funext i; fin_cases i <;> rfl

lemma insert_ev (z : Form M r 2) (Y W : TangentField M) :
    ev (insertTwo z Y) W = (fun x => z x ![Y x,W x]) := by
  funext x
  rw [lev,insert_eval]

lemma insertTwo_smooth (sz : SmoothOnForm U z) (hy : VectorFieldOn M U Y) :
    SmoothOnForm U (insertTwo z Y) := by
  intro V op sub Z hZ
  have s := sz V op sub (Matrix.vecCons Y Z) (by
    intro i
    refine Fin.cases (hy.mono sub) (fun j => hZ j) i)
  have eq (y : M) : (fun i => Matrix.vecCons Y Z i y) =
      Matrix.vecCons (Y y) (fun i => Z i y) := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  simp only [eq] at s
  exact s

lemma evTwoS (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (hy : ∀ᶠ y in 𝓝 x, VF y Y) (hw : ∀ᶠ y in 𝓝 x, VF y W) :
    S x (fun y => z y ![Y y,W y]) := by
  obtain ⟨V,sub,hV,hxV⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) hy)
  have s : SmoothOnForm V z := fun _ o i => sz _ o (fun _ h => (sub (i h)).1)
  rw [← insert_ev]
  exact evS hV (insertTwo_smooth s (Y := Y) fun _ h => (sub h).2.contMDiffWithinAt) hxV hw

variable (g : RiemannianMetric M) (A : Form M r 1)

/-- The connection derivative of z in direction X, evaluated on Y and W. -/
def covTwo (z : Form M r 2) (x : M) (Y W X : TangentField M) :=
  covOne g A (insertTwo z Y) x W X - L (insertTwo z (nabla g X Y)) x (W x)

lemma covTwo_eval (z : Form M r 2) (x : M) (Y W X : TangentField M) :
    covTwo g A z x Y W X =
    covMat A (fun y => z y ![Y y,W y]) X x -
      z x ![Y x,nabla g X W x] - z x ![nabla g X Y x,W x] := by
  rw [covTwo,covOne,insert_ev,insert_eval,insert_eval]

lemma covTwo_flip (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (hy : ∀ᶠ y in 𝓝 x, VF y Y) (hw : ∀ᶠ y in 𝓝 x, VF y W) (X : TangentField M) :
    covTwo g A z x Y W X = -covTwo g A z x W Y X := by
  have e : (fun y => z y ![Y y,W y]) = (-1:ℝ) • (fun y => z y ![W y,Y y]) := by
    funext y
    simpa using pair_flip (z y) (Y y) (W y)
  rw [covTwo_eval,covTwo_eval,e,covMat_smul A (evTwoS op sz hx hw hy),neg_one_smul,
    pair_flip (z x) (Y x) (nabla g X W x),pair_flip (z x) (nabla g X Y x) (W x)]
  abel

lemma covTwo_middle (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (hy : ∀ᶠ y in 𝓝 x, VF y Y) (hX : DF x X) :
    TensorialAt M.model (Geometry.Model M) (fun W => covTwo g A z x Y W X) x := by
  obtain ⟨V,sub,hV,hxV⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) hy)
  have s : SmoothOnForm V z := fun _ o i => sz _ o (fun _ h => (sub (i h)).1)
  have t := covOne_left g A hV hxV
    (insertTwo_smooth s (Y := Y) fun _ h => (sub h).2.contMDiffWithinAt) hX
  constructor
  · intro f W hf hw
    unfold covTwo
    rw [t.smul hf hw,Pi.smul_apply',map_smul,smul_sub]
  · intro W Z hw hz
    unfold covTwo
    rw [t.add hw hz,Pi.add_apply,map_add]
    abel

lemma covTwo_right (z : Form M r 2) (hy : DF x Y) (hw : DF x W) :
    TensorialAt M.model (Geometry.Model M) (covTwo g A z x Y W) x := by
  have t := covOne_right g A (insertTwo z Y) hw
  have e (Z : TangentField M) :
      L (insertTwo z Z) x (W x) = -L (insertTwo z W) x (Z x) :=
    by rw [insert_eval,insert_eval,pair_flip]
  constructor
  · intro f X hf hx
    unfold covTwo
    rw [t.smul hf hx,e,e,nabla_smul_left g hf hx hy,map_smul,smul_sub,smul_neg]
  · intro X Z hx hz
    unfold covTwo
    rw [t.add hx hz,e,e,e,nabla_add_left g hx hz hy,map_add]
    abel

def covTwoTensor (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (hy : ∀ᶠ y in 𝓝 x, VF y Y) :=
  TensorialAt.mkHom₂ (covTwo g A z x Y) x
    (fun _ hX => covTwo_middle g A op sz hx hy hX)
    (fun _ hw => covTwo_right g A z (hy.self_of_nhds.mdifferentiableAt (by simp)) hw)

lemma covTwo_apply (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (hy : ∀ᶠ y in 𝓝 x, VF y Y) (hw : DF x W) (hX : DF x X) :
    covTwoTensor g A op sz hx hy (W x) (X x) = covTwo g A z x Y W X :=
  TensorialAt.mkHom₂_apply _ _ hw hX

lemma vf_near (op : IsOpen U) (hx : x ∈ U) (hy : VectorFieldOn M U Y) :
    ∀ᶠ y in 𝓝 x, VF y Y := by
  filter_upwards [op.mem_nhds hx] with w hw
  exact hy.contMDiffAt (op.mem_nhds hw)

lemma covTwo_smooth (hC : PrincipalConnection P C) (a : M) (u : forms P 2)
    (op : IsOpen U) (sub : U ⊆ P.patch a) (hy : VectorFieldOn M U Y)
    (hw : VectorFieldOn M U W) (hx : VectorFieldOn M U X) :
    SmoothMatrix U (fun z => covTwo g (C a) (u.val a) z Y W X) := by
  intro i j z hz
  have s {B D : TangentField M} (h : VectorFieldOn M U B) (k : VectorFieldOn M U D) :=
    evTwoS (P.opened a) (u.property.1.1 a).1 (sub hz) (vf_near op hz h) (vf_near op hz k)
  simp only [covTwo_eval]
  exact ((((covMat_smooth hC (sub hz) (s hy hw) (vf_near op hz hx)).minus
    (s hy (nabla_smooth g op hx hw))).minus
      (s (nabla_smooth g op hx hy) hw)) i j).contMDiffWithinAt

/-- Negative contraction of the derivative direction with the first form slot. -/
def twoTrace (z : Form M r 2) (x : M) (W : TangentField M) :=
  negativeTrace g x (fun Y X => covTwo g A z x Y W X)

lemma twoTrace_tensor (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U) :
    TensorialAt M.model (Geometry.Model M) (twoTrace g A z x) x := by
  have t (u v : Tangent M x) := covTwo_middle g A op sz hx (extVF u) (extDF v)
  constructor
  · intro f W hf hw
    simp only [twoTrace,negativeTrace,(t _ _).smul hf hw,smul_neg,Finset.smul_sum,
      smul_smul,mul_comm]
  · intro W Z hw hz
    simp only [twoTrace,negativeTrace,(t _ _).add hw hz,smul_add,Finset.sum_add_distrib,neg_add]

open Classical in
def twoLocal (op : IsOpen U) (sz : SmoothOnForm U z) : Form M r 1 := fun x =>
  if hx : x ∈ U then AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
    (TensorialAt.mkHom _ x (twoTrace_tensor g A op sz hx)).toLinearMap else 0

lemma twoLocal_apply (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (hw : DF x W) :
    twoLocal g A op sz x ![W x] = twoTrace g A z x W := by
  rw [twoLocal,dite_eq_left hx]
  exact TensorialAt.mkHom_apply (twoTrace_tensor g A op sz hx) hw

lemma twoLocal_ext (op : IsOpen U) (sz : SmoothOnForm U z) (hx : x ∈ U)
    (v : Fin 1 → Tangent M x) :
    twoLocal g A op sz x v = twoTrace g A z x (extend x (v 0)) := by
  have h := twoLocal_apply g A op sz hx (extDF (v 0))
  rw [ext_self] at h
  exact (congrArg (twoLocal g A op sz x) (show v = ![v 0] by
    funext i; fin_cases i; rfl)).trans h

open Classical in
def coordTwo (op : IsOpen U) (sz : SmoothOnForm U z) (hy : VectorFieldOn M U Y)
    (i j : Fin r) (l : ℂ →L[ℝ] ℝ) : BilinearField M := fun y =>
  if hx : y ∈ U then
    let T := covTwoTensor g A op sz hx (vf_near op hx hy)
    let R := l.toLinearMap.comp (Matrix.entryLinearMap ℝ ℂ i j)
    { toFun := fun v => R.comp (T v).toLinearMap
      map_add' := by intro v w; ext t; simp
      map_smul' := by intro c v; ext t; simp }
  else 0

lemma coordTwo_eq (op : IsOpen U) (sz : SmoothOnForm U z) (hy : VectorFieldOn M U Y)
    (i j : Fin r) (l : ℂ →L[ℝ] ℝ) (hx : x ∈ U) (hw : DF x W) (hX : DF x X) :
    coordTwo g A op sz hy i j l x (W x) (X x) = l (covTwo g A z x Y W X i j) := by
  rw [coordTwo,dite_eq_left hx]
  change l (covTwoTensor g A op sz hx (vf_near op hx hy) (W x) (X x) i j) = _
  rw [covTwo_apply g A op sz hx _ hw hX]

lemma twoTrace_coord (op : IsOpen U) (sz : SmoothOnForm U z) (hy : VectorFieldOn M U Y)
    (i j : Fin r) (l : ℂ →L[ℝ] ℝ) (hx : x ∈ U) :
    l (twoTrace g A z x Y i j) = TensorCalculus.contraction g (coordTwo g A op sz hy i j l) x := by
  simp only [twoTrace,negativeTrace,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,map_neg,
    map_sum,map_smul,smul_eq_mul,TensorCalculus.contraction,traceMetric,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have e := coordTwo_eq g A op sz hy i j l hx (extDF (basis x p)) (extDF (basis x q))
  rw [ext_self,ext_self] at e
  rw [e,covTwo_flip g A op sz hx (extVF _) (vf_near op hx hy)]
  simp

lemma twoLocal_smooth (hC : PrincipalConnection P C) (a : M) (u : forms P 2) :
    SmoothOnForm (P.patch a) (twoLocal g (C a) (P.opened a) (u.property.1.1 a).1) := by
  intro V op sub Z hZ i j
  have sz : SmoothOnForm V (u.val a) := fun _ o s => (u.property.1.1 a).1 _ o (s.trans sub)
  let Y := Z 0
  have hy := hZ 0
  have h (l : ℂ →L[ℝ] ℝ) : ScalarOn M V
      (fun y => l (twoTrace g (C a) (u.val a) y Y i j)) := by
    have s : bilinearOn V (coordTwo g (C a) op sz hy i j l) := by
      intro D od sd W X hw hx
      have sm := covTwo_smooth g hC a u od (sd.trans sub) (hy.mono sd) hw hx i j
      intro y hyy
      apply ContMDiffAt.contMDiffWithinAt
      apply (l.contDiff.contDiffAt.comp_contMDiffAt (sm.contMDiffAt
        (od.mem_nhds hyy))).congr_of_eventuallyEq
      filter_upwards [od.mem_nhds hyy] with z hz
      exact coordTwo_eq g (C a) op sz hy i j l (sd hz)
        ((hw.contMDiffAt (od.mem_nhds hz)).mdifferentiableAt (by simp))
        ((hx.contMDiffAt (od.mem_nhds hz)).mdifferentiableAt (by simp))
    exact (contraction_smooth g _ op s).congr fun y hyy =>
      twoTrace_coord g (C a) op sz hy i j l hyy
  intro y hyV
  have m (l : ℂ →L[ℝ] ℝ) := Complex.ofRealCLM.contDiff.contDiffAt.comp_contMDiffAt
    ((h l).contMDiffAt (op.mem_nhds hyV))
  have t := (m Complex.reCLM).add ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contDiff.contDiffAt.comp_contMDiffAt
    (m Complex.imCLM))
  apply ContMDiffAt.contMDiffWithinAt
  apply t.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hyV] with w hw
  have eq : (fun k => Z k w) = ![Y w] := by funext k; fin_cases k; rfl
  rw [eq,twoLocal_apply g (C a) _ _ (sub hw)
    (show DF w Y from (hy.contMDiffAt (op.mem_nhds hw)).mdifferentiableAt (by simp))]
  simpa [mul_comm] using (Complex.re_add_im (twoTrace g (C a) (u.val a) w Y i j)).symm

def twoFamily (C : M → Form M r 1) (u : forms P 2) : Loc M r 1 := fun a =>
  twoLocal g (C a) (P.opened a) (u.property.1.1 a).1

lemma twoFamily_mem (hC : PrincipalConnection P C) (u : forms P 2) :
    AdjointForm P (twoFamily g C u) := by
  have hu := ((sections_forms P 2 _).mp u.property).1
  refine ⟨fun a => ⟨twoLocal_smooth g hC a u,?_⟩,?_⟩
  · intro y hy v
    rw [twoFamily,twoLocal_ext _ _ _ _ hy]
    apply G.lie.neg_mem
    apply G.lie.sum_mem
    intro i _
    apply G.lie.sum_mem
    intro j _
    apply G.lie.smul_mem
    simp only [covTwo_eval]
    refine G.lie.sub_mem (G.lie.sub_mem ?_ ((hu.1 a).2 y hy _)) ((hu.1 a).2 y hy _)
    apply covMat_mem hC hy (evTwoS (P.opened a) (hu.1 a).1 hy (extVF _) (extVF _))
    filter_upwards [(P.opened a).mem_nhds hy] with z hz
    exact (hu.1 a).2 z hz _
  · intro a b y hy v
    let D := BundleConstruction.conjMap (P.t a b y)
    change twoFamily g C u b y v = D (twoFamily g C u a y v)
    rw [twoFamily,twoFamily,twoLocal_ext _ _ _ _ hy.2,twoLocal_ext _ _ _ _ hy.1]
    simp only [twoTrace,negativeTrace,map_neg,map_sum,map_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [covTwo_eval,covTwo_eval,map_sub D,map_sub D]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ (hu.2 a b y hy _)) (hu.2 a b y hy _)
    apply covMat_change hC hy
      (evTwoS (P.opened a) (hu.1 a).1 hy.1 (extVF _) (extVF _))
      (evTwoS (P.opened b) (hu.1 b).1 hy.2 (extVF _) (extVF _))
    filter_upwards [((P.opened a).inter (P.opened b)).mem_nhds hy] with z hz
    exact hu.2 a b z hz _

lemma twoTrace_add {w : Form M r 2} (op : IsOpen U) (hx : x ∈ U)
    (sz : SmoothOnForm U z) (sw : SmoothOnForm U w) (v : Tangent M x) :
    twoTrace g A (z+w) x (extend x v) =
    twoTrace g A z x (extend x v) + twoTrace g A w x (extend x v) := by
  have e (u : Tangent M x) (X : TangentField M) :
      covTwo g A (z+w) x (extend x u) (extend x v) X =
      covTwo g A z x (extend x u) (extend x v) X +
      covTwo g A w x (extend x u) (extend x v) X := by
    have d := covMat_add A (evTwoS op sz hx (extVF u) (extVF v))
      (evTwoS op sw hx (extVF u) (extVF v)) X
    simp only [covTwo_eval,Pi.add_apply,add_apply]
    exact (congrArg (fun m => m - _ - _) d).trans (by abel)
  simp only [twoTrace,negativeTrace,e,smul_add,Finset.sum_add_distrib,neg_add]

lemma twoTrace_smul (op : IsOpen U) (hx : x ∈ U)
    (sz : SmoothOnForm U z) (c : ℝ) (v : Tangent M x) :
    twoTrace g A (c • z) x (extend x v) = c • twoTrace g A z x (extend x v) := by
  have e (u : Tangent M x) (X : TangentField M) :
      covTwo g A (c • z) x (extend x u) (extend x v) X =
      c • covTwo g A z x (extend x u) (extend x v) X := by
    have d := covMat_smul A (evTwoS op sz hx (extVF u) (extVF v)) c X
    simp only [covTwo_eval,Pi.smul_apply,smul_apply,smul_sub]
    exact congrArg (fun m => m - _ - _) d
  simp only [twoTrace,negativeTrace,e,smul_neg,Finset.smul_sum,smul_smul,mul_comm]

def codiffTwo (hC : PrincipalConnection P C) : forms P 2 →ₗ[ℝ] forms P 1 where
  toFun u := ⟨_,normalized_mem (twoFamily_mem g hC u)⟩
  map_add' u w := by
    apply sections_ext
    intro a y hy v
    simp only [normalize,hy,↓reduceIte,Submodule.coe_add,Pi.add_apply,add_apply,
      twoFamily,twoLocal_ext _ _ _ _ hy]
    exact twoTrace_add g (C a) (P.opened a) hy (u.property.1.1 a).1 (w.property.1.1 a).1 _
  map_smul' c u := by
    apply sections_ext
    intro a y hy v
    simp only [normalize,hy,↓reduceIte,RingHom.id_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_apply,twoFamily,twoLocal_ext _ _ _ _ hy]
    exact twoTrace_smul g (C a) (P.opened a) hy (u.property.1.1 a).1 c _

lemma codiffTwo_formula (hC : PrincipalConnection P C) (u : forms P 2)
    (a y : M) (hy : y ∈ P.patch a) (v : Tangent M y) :
    part ((codiffTwo g hC u).val a) y v = twoTrace g (C a) (u.val a) y (extend y v) := by
  simp only [part,codiffTwo,LinearMap.coe_mk,AddHom.coe_mk,normalize,hy,↓reduceIte,twoFamily,
    twoLocal_ext _ _ _ _ hy]

end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold Matrix
namespace IndexGeometry.GEO12.ASD
open Geometry Gauge Support.HodgeSquare
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
set_option maxHeartbeats 1200000

lemma trace_pair_on (G : StructureGroup r) {b : Frame M x} (hb : orthonormal g x b)
    (f h : Tangent M x →ₗ[ℝ] Mat r) :
    traceMetric g x (fun v w => G.inner (f v) (h w)) = ∑ i, G.inner (f (b i)) (h (b i)) := by
  have e (v : Tangent M x) : sharp g x (g.g x v) = v := by
    apply Transport.Native.metric_ext g
    intro i
    rw [Transport.Native.sharp_basis,g.symm]
  have a (i) : G.inner (f (b i)) (h (b i)) =
      ∑ j, ∑ k, (gram g x (basis x))⁻¹ j k *
        G.inner (f (basis x j)) (h (b.repr (basis x k) i • b i)) := by
    conv_lhs => arg 1; arg 2; rw [← e (b i)]
    simp only [sharp,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      coord hb,mul_assoc]
  simp_rw [a]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum,← map_sum,← map_sum,b.sum_repr]

def twoPair (g : RiemannianMetric M) (G : StructureGroup r) {x : M}
    (a z : FormAt x (Mat r) 2) :=
  (2:ℝ)⁻¹ * traceMetric g x (fun v w => traceMetric g x
    (fun u t => G.inner (a ![v,u]) (z ![w,t])))

lemma pair2_eq (G : StructureGroup r) (g : RiemannianMetric M) (u w : Form M r 2) (x : M) :
    formPair g (fun a b => G.inner a b) u w x = twoPair g G (u x) (w x) := by
  let E : (Fin M.dim × Fin M.dim) ≃ (Fin 2 → Fin M.dim) :=
    { toFun := fun p => ![p.1,p.2]
      invFun := fun t => (t 0,t 1)
      left_inv := fun _ => rfl
      right_inv := by intro t; funext i; fin_cases i <;> rfl }
  have eq (f : (Fin 2 → Fin M.dim) → ℝ) : ∑ i, f i = ∑ i, ∑ j, f ![i,j] :=
    (E.sum_comp f).symm.trans (Fintype.sum_prod_type _)
  have e (i j : Fin M.dim) : (fun k => basis x (![i,j] k)) = ![basis x i,basis x j] := by
    funext k; fin_cases k <;> rfl
  simp only [formPair,eq,e,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    twoPair,traceMetric,Finset.mul_sum,mul_assoc,show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

def evalSecond (a : FormAt x (Mat r) 2) (v : Tangent M x) : Tangent M x →ₗ[ℝ] Mat r :=
  (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (a.curryLeft v)

def evalFirst (a : FormAt x (Mat r) 2) (v : Tangent M x) : Tangent M x →ₗ[ℝ] Mat r where
  toFun u := a.curryLeft u ![v]
  map_add' u w := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

lemma twoPair_on (G : StructureGroup r) {b : Frame M x} (hb : orthonormal g x b)
    (a z : FormAt x (Mat r) 2) :
    twoPair g G a z = (2:ℝ)⁻¹ * ∑ i, ∑ j, G.inner (a ![b i,b j]) (z ![b i,b j]) := by
  have h (v w : Tangent M x) : traceMetric g x (fun u t => G.inner (a ![v,u]) (z ![w,t])) =
      ∑ i, G.inner (a ![v,b i]) (z ![w,b i]) :=
    by
      have aux (d : FormAt x (Mat r) 2) (s t : Tangent M x) : evalSecond d s t = d ![s,t] := by
        change d (Matrix.vecCons s (fun _ => t)) = _
        congr 1; funext i; fin_cases i <;> rfl
      simpa only [aux] using trace_pair_on G hb (evalSecond a v) (evalSecond z w)
  unfold twoPair
  simp_rw [h]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  have m (j) : ∑ i, G.inner (a ![b i,b j]) (z ![b i,b j]) =
      traceMetric g x (fun u t => G.inner (a ![u,b j]) (z ![t,b j])) :=
    (trace_pair_on G hb (evalFirst a (b j)) (evalFirst z (b j))).symm
  simp_rw [m]
  simp only [traceMetric,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold Matrix
namespace IndexGeometry.GEO12.ASD
open Geometry Gauge Support.HodgeSquare
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
  {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
set_option maxHeartbeats 1200000

/-- Sum over completions of the two input indices to an orthonormal frame.
The two orientation signs cancel. -/
lemma star_pair (G : StructureGroup r) {a s z : FormAt x (Mat r) 2}
    (hs : hodgeStar g o x (show 2+2=M.dim from dim.symm) a s)
    (hz : hodgeStar g o x (show 2+2=M.dim from dim.symm) z z) :
    twoPair g G s z = twoPair g G a z := by
  obtain ⟨b,hb⟩ := existsON g x
  let F (u : FormAt x (Mat r) 2) := fun t : Fin 2 → Fin M.dim =>
    (G.inner (u (b ∘ t)) (z (b ∘ t)) : ℂ)
  have van (u) (t) (ht : ¬Function.Injective t) : F u t = 0 := by
    unfold F
    rw [z.map_eq_zero_of_not_injective _ (fun hi => ht hi.of_comp),map_zero,Complex.ofReal_zero]
  let A : (Fin 2 ⊕ Fin 2) ≃ Fin M.dim := finSumFinEquiv.trans (finCongr dim.symm)
  have e : ∑ t, F s t = ∑ t, F a t := by
    apply mul_left_cancel₀ (show (Nat.factorial 2 : ℂ) ≠ 0 by norm_num [Nat.factorial])
    rw [← Support.HodgeAdjoint.countExtensions ((Equiv.sumComm _ _).trans A) (F s) (van s),
      ← Support.HodgeAdjoint.countExtensions A (F a) (van a)]
    apply Finset.sum_congr rfl
    intro σ _
    have h (u v : FormAt x (Mat r) 2) (hu : hodgeStar g o x (show 2+2=M.dim from dim.symm) u v) :
        v (b ∘ (fun i => σ (A (.inr i)))) =
        o.sign x (b.reindex σ.symm) • u (b ∘ (fun i => σ (A (.inl i)))) := by
      have H := hu _ (reindexON hb σ)
      simp only [Module.Basis.reindex_apply,Equiv.symm_symm] at H
      exact H
    change (G.inner (s (b ∘ (fun i => σ (A (.inr i))))) (z (b ∘ (fun i => σ (A (.inr i))))) : ℂ) = _
    rw [h _ _ hs,h _ _ hz,map_smul,map_smul,LinearMap.smul_apply,smul_smul,
      ← sq,← sq_abs,o.unit,one_pow,one_smul]
  let E : (Fin M.dim × Fin M.dim) ≃ (Fin 2 → Fin M.dim) :=
    { toFun := fun p => ![p.1,p.2]
      invFun := fun t => (t 0,t 1)
      left_inv := fun _ => rfl
      right_inv := by intro t; funext i; fin_cases i <;> rfl }
  have q (u) : (∑ t, F u t) = ↑(∑ i, ∑ j, G.inner (u ![b i,b j]) (z ![b i,b j])) := by
    rw [← E.sum_comp,Fintype.sum_prod_type,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    have t : b ∘ E (i,j) = ![b i,b j] := by funext k; fin_cases k <;> rfl
    unfold F; rw [t]
  rw [q,q,Complex.ofReal_inj] at e
  rw [twoPair_on G hb,twoPair_on G hb,e]

lemma project_pair (G : StructureGroup r) {a s z : FormAt x (Mat r) 2}
    (h : twoPair g G s z = twoPair g G a z) :
    twoPair g G ((2:ℝ)⁻¹ • (a+s)) z = twoPair g G a z := by
  obtain ⟨b,hb⟩ := existsON g x
  rw [twoPair_on G hb,twoPair_on G hb] at h ⊢
  simp only [smul_apply,add_apply,map_smul,map_add,
    LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib]
  linarith
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601 TensorCalculus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
    {P : Principal M G} {C : M → Form M r 1}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {U : Set M} {A b : Form M r 1} {z : Form M r 2} {X Y W : TangentField M}
open Transport

def innerTensor (G : StructureGroup r) (u v : Tangent M x →ₗ[ℝ] Mat r) :
    Tangent M x →ₗ[ℝ] Cotangent M x where
  toFun p := (G.inner (u p)).comp v
  map_add' := by intro p q; ext t; simp
  map_smul' := by intro c p; ext t; simp

def oneTensor (b c : forms P 1) : BilinearField M :=
  fun x => innerTensor G (L (b.val x) x) (L (c.val x) x)

lemma oneTensor_smooth (b c : forms P 1) : bilinearOn univ (oneTensor b c) := by
  intro U op _ X Y hx hy x h
  apply ContMDiffAt.contMDiffWithinAt
  apply (pairing_smooth G
    (evS (P.opened x) (b.property.1.1 x).1 (P.covers x) (vf_near op h hx))
    (evS (P.opened x) (c.property.1.1 x).1 (P.covers x) (vf_near op h hy))).congr_of_eventuallyEq
  filter_upwards [(P.opened x).mem_nhds (P.covers x)] with y hy
  change G.inner (b.val y y (fun _ => X y)) (c.val y y (fun _ => Y y)) = _
  rw [b.property.1.2 x y y ⟨hy,P.covers y⟩,c.property.1.2 x y y ⟨hy,P.covers y⟩]
  exact G.invariant _ (P.group x y y ⟨hy,P.covers y⟩) _
    ((b.property.1.1 x).2 y hy _) _ ((c.property.1.1 x).2 y hy _)

lemma pair1_smooth (g : RiemannianMetric M) (b c : forms P 1) :
    ScalarOn M univ (fun y => formPair g (fun a b => G.inner a b) (b.val y) (c.val y) y) :=
  (contraction_smooth g _ isOpen_univ (oneTensor_smooth b c)).congr
    fun y _ => pair1_eq G g (b.val y) (c.val y) y

def fluxTensor (b : forms P 1) (u : forms P 2) (W : TangentField M) : BilinearField M :=
  fun x => innerTensor G (L (b.val x) x) (L (insertTwo (u.val x) W) x)

lemma fluxTensor_eq (b : forms P 1) (u : forms P 2) (W : TangentField M)
    (x : M) (v w : Tangent M x) :
    fluxTensor b u W x v w =
      G.inner (part (b.val x) x v) (u.val x x ![W x,w]) := by
  change G.inner _ (L (insertTwo (u.val x) W) x w) = _
  rw [insert_eval]
  rfl

lemma fluxTensor_local (b : forms P 1) (u : forms P 2) (W X Y : TangentField M)
    (a x : M) (h : x ∈ P.patch a) :
    fluxTensor b u W x (X x) (Y x) =
      G.inner (ev (b.val a) X x) (u.val a x ![W x,Y x]) := by
  rw [fluxTensor_eq,part,b.property.1.2 a x x ⟨h,P.covers x⟩,u.property.1.2 a x x ⟨h,P.covers x⟩]
  exact G.invariant _ (P.group a x x ⟨h,P.covers x⟩) _
    ((b.property.1.1 a).2 x h _) _ ((u.property.1.1 a).2 x h _)

lemma fluxTensor_smooth (b : forms P 1) (u : forms P 2) (hw : VectorFieldOn M U W) :
    bilinearOn U (fluxTensor b u W) := by
  intro V op sub X Y hx hy x h
  apply ContMDiffAt.contMDiffWithinAt
  apply (pairing_smooth G
    (evS (P.opened x) (b.property.1.1 x).1 (P.covers x) (vf_near op h hx))
    (evTwoS (P.opened x) (u.property.1.1 x).1 (P.covers x)
      (vf_near op h (hw.mono sub)) (vf_near op h hy))).congr_of_eventuallyEq
  filter_upwards [(P.opened x).mem_nhds (P.covers x)] with y hy
  exact fluxTensor_local b u W X Y x y hy

variable (g : RiemannianMetric M)

/-- Contract the one-form with the second slot of the two-form in the fiber metric. -/
def fluxTwo (b : forms P 1) (u : forms P 2) : OneForm M := fun x =>
  { toFun := fun v => traceMetric g x fun p q =>
      G.inner (part (b.val x) x p) (evalFirst (u.val x x) q v)
    map_add' := by
      intro v w
      simp only [traceMetric,map_add,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [traceMetric,map_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

lemma fluxTwo_eq (b : forms P 1) (u : forms P 2) (W : TangentField M) (x : M) :
    fluxTwo g b u x (W x) = TensorCalculus.contraction g (fluxTensor b u W) x := by
  simp only [TensorCalculus.contraction,fluxTensor_eq]
  rfl

lemma fluxTwo_smooth (b : forms P 1) (u : forms P 2) :
    CovectorFieldOn M univ (fluxTwo g b u) := by
  intro V op _ W hw
  exact (contraction_smooth g _ op (fluxTensor_smooth b u hw)).congr
    fun x _ => fluxTwo_eq g b u W x

lemma fluxTensor_derivative (hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2)
    (x : M) (v w p q : Tangent M x) :
    bilinearD g (fluxTensor b u (extend x w)) x v p q -
      fluxTensor b u (nabla g (extend x v) (extend x w)) x p q =
    G.inner (part (b.val x) x p)
      (covTwo g (C x) (u.val x) x (extend x w) (extend x q) (extend x v)) +
    G.inner (covOne g (C x) (b.val x) x (extend x p) (extend x v))
      (u.val x x ![w,q]) := by
  have eq : (fun y => fluxTensor b u (extend x w) y (extend x p y) (extend x q y)) =ᶠ[𝓝 x]
      (fun y => G.inner (ev (b.val x) (extend x p) y)
        (u.val x y ![extend x w y,extend x q y])) := by
    filter_upwards [(P.opened x).mem_nhds (P.covers x)] with y hy
    exact fluxTensor_local b u _ _ _ x y hy
  have t := cov_pairing
    (evS (P.opened x) (b.property.1.1 x).1 (P.covers x) (extVF p))
    (evTwoS (P.opened x) (u.property.1.1 x).1 (P.covers x) (extVF w) (extVF q))
    (G := G) ((b.property.1.1 x).2 x (P.covers x) _) ((u.property.1.1 x).2 x (P.covers x) _)
    (C x) (extend x v) ((hC.1 x).2 x (P.covers x) _)
  unfold bilinearD
  rw [d_congr eq]
  simp only [ext_self] at t ⊢
  rw [t,covTwo_eval,covOne]
  simp only [fluxTensor_eq,nabla,ext_self,ev,map_sub,LinearMap.sub_apply]
  change _ = _ + (_ - G.inner (part (b.val x) x (leviCivita g (extend x p) x v))
    (u.val x x ![w,q]))
  abel

lemma fluxTwo_derivative (hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2)
    (x : M) (v w : Tangent M x) :
    g.g x (leviCivita g (raised g (fluxTwo g b u)) x v) w =
    traceMetric g x (fun p q =>
      G.inner (part (b.val x) x p)
        (covTwo g (C x) (u.val x) x (extend x w) (extend x q) (extend x v)) +
      G.inner (covOne g (C x) (b.val x) x (extend x p) (extend x v))
        (u.val x x ![w,q])) := by
  have e := covectorD_eval g (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (show CovectorFieldOn M (extChartAt M.model x).source (fluxTwo g b u) from
      fun W hw _ => fluxTwo_smooth g b u W hw (subset_univ _))
    (Native.extend_smooth x v) (Native.extend_smooth x w)
  unfold covectorD dualD at e
  simp only [fluxTwo_eq] at e
  simp only [nabla,ext_self] at e
  rw [e]
  rw [contraction_derivative g _ (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (fluxTensor_smooth b u (Native.extend_smooth x w)),TensorCalculus.contraction,
    ← trace_sub]
  exact congrArg (traceMetric g x) (funext fun p => funext fun q =>
    fluxTensor_derivative g hC b u x v w p q)
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601 TensorCalculus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
    {P : Principal M G} {C : M → Form M r 1}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {U : Set M} {A b : Form M r 1} {z : Form M r 2} {X Y W : TangentField M}
variable (g : RiemannianMetric M)

def doubleTrace (x : M) (F : Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ) :=
  traceMetric g x (fun v w => traceMetric g x (F v w))

lemma doubleTrace_add (x : M) (F H : Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ) :
    doubleTrace g x (fun v w p q => F v w p q + H v w p q) =
    doubleTrace g x F + doubleTrace g x H := by
  simp only [doubleTrace,traceMetric,mul_add,Finset.sum_add_distrib]

lemma doubleTrace_exchange (x : M) (F : Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ) :
    doubleTrace g x (fun v w p q => F p q v w) = doubleTrace g x F :=
  (trace_exchange g F).symm

def curlTerm (_hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2)
    (x : M) (v w p q : Tangent M x) :=
  G.inner (covOne g (C x) (b.val x) x (extend x p) (extend x v)) (u.val x x ![w,q])

def adjTerm (_hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2)
    (x : M) (v w p q : Tangent M x) :=
  G.inner (part (b.val x) x p)
    (covTwo g (C x) (u.val x) x (extend x w) (extend x q) (extend x v))

lemma curl_contraction (hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2) (x : M) :
    twoPair g G ((curl hC b).val x x) (u.val x x) =
      doubleTrace g x (curlTerm g hC b u x) := by
  have e (v w p q : Tangent M x) :
      G.inner ((curl hC b).val x x ![v,p]) (u.val x x ![w,q]) =
        curlTerm g hC b u x v w p q + curlTerm g hC b u x p q v w := by
    have d : (curl hC b).val x x ![v,p] =
        covOne g (C x) (b.val x) x (extend x p) (extend x v) -
        covOne g (C x) (b.val x) x (extend x v) (extend x p) := by
      rw [curl_eq hC b x x (P.covers x),dA_covMat]
      simp only [covOne,nabla,ext_self,Matrix.cons_val_zero,Matrix.cons_val_one,
        coordinate_symmetry g x v p]
      abel
    unfold curlTerm
    rw [d,map_sub,LinearMap.sub_apply,pair_flip (u.val x x) q w,map_neg,sub_eq_add_neg]
  unfold twoPair
  simp_rw [e]
  change (2:ℝ)⁻¹ * doubleTrace g x _ = _
  rw [doubleTrace_add g x (curlTerm g hC b u x)
    (fun v w p q => curlTerm g hC b u x p q v w),doubleTrace_exchange]
  ring

lemma adj_contraction (hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2) (x : M) :
    formPair g (fun a b => G.inner a b) (b.val x) ((codiffTwo g hC u).val x) x =
      -doubleTrace g x (adjTerm g hC b u x) := by
  rw [pair1_eq,← doubleTrace_exchange]
  have e (p q : Tangent M x) :
      G.inner (part (b.val x) x p) (part ((codiffTwo g hC u).val x) x q) =
      -traceMetric g x (fun v w => adjTerm g hC b u x v w p q) := by
    rw [codiffTwo_formula g hC u x x (P.covers x),
      ← trace_swap g (x := x) (fun v w => adjTerm g hC b u x v w p q)]
    simp only [twoTrace,negativeTrace,map_neg,map_sum,map_smul,smul_eq_mul,traceMetric,adjTerm]
  simp_rw [e]
  simp only [doubleTrace,traceMetric,mul_neg,Finset.sum_neg_distrib]

lemma curl_pointwise (hC : PrincipalConnection P C) (b : forms P 1) (u : forms P 2) (x : M) :
    formPair g (fun a b => G.inner a b) ((curl hC b).val x) (u.val x) x =
    formPair g (fun a b => G.inner a b) (b.val x) ((codiffTwo g hC u).val x) x +
      Geometry.divergence g (raised g (fluxTwo g b u)) x := by
  rw [pair2_eq,curl_contraction g hC b u,adj_contraction g hC b u,Geometry.divergence]
  simp_rw [fluxTwo_derivative g hC b u]
  change _ = _ + doubleTrace g x (fun v w p q =>
    adjTerm g hC b u x v w p q + curlTerm g hC b u x v w p q)
  rw [doubleTrace_add,neg_add_cancel_left]

theorem curl_adjoint (hc : Closed M) (hC : PrincipalConnection P C)
    (R : ChartPartition M) (b : forms P 1) (u : forms P 2) :
    pair g G R (curl hC b).val u.val = pair g G R b.val (codiffTwo g hC u).val := by
  apply ibp_general hc g R (raised g (fluxTwo g b u))
    (raised_smooth g isOpen_univ (fluxTwo_smooth g b u))
  · exact contMDiffOn_univ.mp (pair1_smooth g b (codiffTwo g hC u)) |>.continuous
  exact curl_pointwise g hC b u

def plusAdjoint (o : Orientation M) (dim : M.dim = 4) (hC : PrincipalConnection P C) :
    plusForms P g o dim →ₗ[ℝ] forms P 1 :=
  (codiffTwo g hC).comp (Submodule.inclusion (show plusForms P g o dim ≤ forms P 2 from
    fun _ h => h.1))

theorem dPlus_adjoint (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (hC : PrincipalConnection P C) (R : ChartPartition M)
    (b : forms P 1) (z : plusForms P g o dim) :
    pair g G R (dPlus g o dim hC b).val z.val =
      pair g G R b.val (plusAdjoint g o dim hC z).val := by
  let u : forms P 2 := ⟨z.val,z.property.1⟩
  refine Eq.trans ?_ (curl_adjoint g hc hC R b u)
  unfold pair
  apply congrArg (Gauge.integral g R)
  funext x
  rw [pair2_eq,pair2_eq]
  exact project_pair G (star_pair (dim := dim) G (star_spec g o dim ((curl hC b).val x x))
    (show SD g o dim (u.val x x) from z.property.2 x x (P.covers x)))
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold}

lemma constant_neighborhood (hc : Closed M) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ f : M → ℝ, ScalarOn M univ f →
      (∀ y v, Geometry.d f y v = 0) → ∀ y ∈ U, f y = f x := by
  let e := extChartAt M.model x
  have h : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ M.model.boundary M
    rw [hc.2]
    simp
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (show e.target ∈ 𝓝 (e x) from mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp h))
  let B := Metric.ball (e x) r
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hm : e x ∈ B := Metric.mem_ball_self hr
  refine ⟨e.source ∩ e ⁻¹' B, (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball,⟨hx,hm⟩,?_⟩
  intro f hf df y hy
  have k {t} (ht : t ∈ B) : MDifferentiableAt 𝓘(ℝ, Model M) M.model e.symm t :=
    (mdifferentiableWithinAt_extChartAt_symm (sub ht)).mdifferentiableAt
      (mem_of_superset (Metric.isOpen_ball.mem_nhds ht) (sub.trans (extChartAt_target_subset_range x)))
  have sf (z : M) := (hf.contMDiffAt (x := z) univ_mem).mdifferentiableAt (by simp)
  have F : DifferentiableOn ℝ (f ∘ e.symm) B := by
    intro t ht
    exact (mdifferentiableAt_iff_differentiableAt.mp ((sf _).comp t (k ht))).differentiableWithinAt
  have dF : B.EqOn (fderiv ℝ (f ∘ e.symm)) 0 := by
    intro t ht
    have E := mfderiv_comp t (sf _) (k ht)
    rw [mfderiv_eq_fderiv] at E
    ext v
    exact (DFunLike.congr_fun E v).trans (df _ _)
  have q := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e x) r).isPreconnected F dF hy.2 hm
  simpa only [Function.comp_apply,e.left_inv hy.1,e.left_inv hx] using q


variable {r : ℕ} {G : StructureGroup r} {P : Principal M G} {C : M → Form M r 1}

def sectionSquare (u : forms P 0) (x : M) :=
  G.inner (val0 (u.val x) x) (val0 (u.val x) x)

lemma sectionSquare_smooth (g : RiemannianMetric M) (u : forms P 0) :
    ScalarOn M univ (sectionSquare u) :=
  (pair0_smooth g u u).congr (fun y _ => (pair0_eq g (u.val y) (u.val y) y).symm)

lemma parallel_square (hC : PrincipalConnection P C)
    (u : forms P 0) (hu : grad hC u = 0) (x : M) (v : Tangent M x) :
    Geometry.d (sectionSquare u) x v = 0 := by
  have h : sectionSquare u =ᶠ[𝓝 x] fun y =>
      G.inner (val0 (u.val x) y) (val0 (u.val x) y) := by
    filter_upwards [(P.opened x).mem_nhds (P.covers x)] with y hy
    rw [sectionSquare,val0_change u x y hy]
    exact G.invariant _ (P.group x y y ⟨hy,P.covers y⟩) _
      ((u.property.1.1 x).2 y hy _) _ ((u.property.1.1 x).2 y hy _)
  have s := val_smooth (P.opened x) (P.covers x) (u.property.1.1 x).1
  have m : val0 (u.val x) x ∈ G.lie := (u.property.1.1 x).2 x (P.covers x) _
  have t := cov_pairing (G := G) s s m m (C x) (extend x v) ((hC.1 x).2 x (P.covers x) _)
  have dgrad : part ((grad hC u).val x) x (extend x v x) =
      covMat (C x) (val0 (u.val x)) (extend x v) x :=
    (grad_formula hC u x x (P.covers x) _).trans (first_formula _ _ _)
  rw [hu] at dgrad
  change (0 : Mat r) = _ at dgrad
  rw [ext_self,← dgrad,map_zero,map_zero,LinearMap.zero_apply,add_zero] at t
  rw [TensorCalculus.d_congr h]
  exact t

/-- A parallel section has locally constant squared norm. Evaluation at
a finite set of centers of coordinate balls is therefore injective. -/
theorem finite_parallel (hc : Closed M) (g : RiemannianMetric M)
    (hC : PrincipalConnection P C) : FiniteDimensional ℝ (LinearMap.ker (grad hC)) := by
  let : CompactSpace M := hc.1
  choose U op base const using constant_neighborhood hc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,base x⟩)
  let E : LinearMap.ker (grad hC) →ₗ[ℝ] (↥s → Mat r) :=
    { toFun := fun u a => val0 (u.val.val a.val) a.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective E ?_
  suffices h : ∀ u : LinearMap.ker (grad hC), E u = 0 → u = 0 by
    intro u v e
    exact sub_eq_zero.mp (h (u-v) (show E u - E v = 0 from sub_eq_zero.mpr e))
  intro u he
  have diag (x : M) : val0 (u.val.val x) x = 0 := by
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have e : val0 (u.val.val a) a = 0 := congrFun he ⟨a,ha⟩
    have q := const a _ (sectionSquare_smooth g u.val)
      (parallel_square hC u.val u.property) x hx
    unfold sectionSquare at q
    rw [e,map_zero] at q
    by_contra hn
    exact (G.positive _ ((u.val.property.1.1 x).2 x (P.covers x) _) hn).ne' q
  apply Subtype.ext
  apply diagonal_zero
  intro x
  apply AlternatingMap.ext
  intro v
  rw [zero_eval (u.val.val x),diag,zero_apply]

theorem descent_zero (hc : Closed M) (g : RiemannianMetric M) (hC : PrincipalConnection P C) :
    Descent (LinearMap.ker (grad hC)) ⊥ (LinearMap.ker (grad hC)) := by
  let := finite_parallel hc g hC
  refine descend le_rfl bot_le inferInstance ?_
  rintro ⟨a,b⟩ ha hb
  refine ⟨(⟨a,ha⟩,⟨b,hb⟩),by simp,?_⟩
  rintro ⟨c,d⟩ ⟨h,k⟩
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp h).symm) (Subtype.ext (sub_eq_zero.mp k).symm)

end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601 TensorCalculus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
    {P : Principal M G} {C : M → Form M r 1}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {U : Set M} {A b : Form M r 1} {z : Form M r 2} {X Y W : TangentField M}
open scoped CompactlySupported
open MeasureTheory Transport SmoothManifolds Atlas P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

theorem divergence_vanish (hc : Closed M) (g : RiemannianMetric M)
    (Y : TangentField M) (hy : VectorFieldOn M univ Y)
    (hn : ∀ x, 0 ≤ Geometry.divergence g Y x) (x : M) : Geometry.divergence g Y x = 0 := by
  let : CompactSpace M := hc.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let X : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field Y, fun y => (smooth_genome isOpen_univ Y).mp hy y (mem_univ _)⟩
  have eq := Support.Integration.divergenceComparison M g (metric g) (pairing_eq g)
    (connection g) X Y (fun _ v => pointDerivative_eq g isOpen_univ hy (mem_univ _) v)
  obtain ⟨D,hd,hzero⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless
    (metric g) (connection g) (isLeviCivita g) ((Support.Integration.boundary_eq M).trans hc.2)
    X (isClosed_closure.isCompact)
  have e (y : M) : D y = Geometry.divergence g Y y := by rw [← eq,← hd]
  obtain ⟨μ,hr,hfin,he,_⟩ := measure_chart_exists (metric g)
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  let : μ.Regular := hr
  have hi : Integrable D μ := D.continuous.integrable_of_hasCompactSupport D.hasCompactSupport
  have hD : ⇑D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ ⇑D from fun y => (hn y).trans_eq (e y).symm) hi).mp ((he D).trans hzero)
  rw [← e]
  by_contra h
  let c := chart M x
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hm := M.compatible (chart_mem_atlas _ x)
  let V := {y : c.source | D y.val ≠ 0}
  have small : μ.comap (Subtype.val : c.source → M) V = 0 := by
    rw [(MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply]
    apply measure_mono_null _ (ae_iff.mp hD)
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  have cw : Continuous (chartWeight (metric g) K c hm) :=
    (density_properties (metric g)).2.2.1 K c hm
  rw [measure_chart_local (metric g) μ he K c hm,
    withDensity_apply_eq_zero cw.measurable.ennreal_ofReal,
    (chartEmbedding_measurableEmbedding c).comap_apply] at small
  apply (Measure.measure_pos_of_mem_nhds volume (x := extChartAt M.model x x) ?_).ne' small
  let E := extChartAt M.model x
  have hi' : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ M.model.boundary M
    simp [hc.2]
  have ht : E.target ∈ 𝓝 (E x) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp hi')
  have hs : D (E.symm (E x)) ≠ 0 := by rw [E.left_inv (mem_extChartAt_source x)]; exact h
  have hv : ∀ᶠ z in 𝓝 (E x), D (E.symm z) ≠ 0 :=
    (D.continuous.continuousAt.comp (continuousAt_extChartAt_symm x)).eventually_ne hs
  filter_upwards [ht,hv] with z hz hz'
  have hmz : E.symm z ∈ c.source := by
    have t := E.map_target hz
    rw [show E = extChartAt M.model x from rfl,extChartAt_source] at t
    exact t
  let p : c.source := ⟨E.symm z,hmz⟩
  refine ⟨p,⟨?_,hz'⟩,(Support.AtlasComparison.extValue M x (E.symm z)).symm.trans (E.right_inv hz)⟩
  apply (ENNReal.ofReal_pos.mpr _).ne'
  rw [chartWeight,(density_coordinates (metric g) K c hm p).1]
  exact (density_coordinates (metric g) K c hm p).2
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601 TensorCalculus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
    {P : Principal M G} {C : M → Form M r 1}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {U : Set M} {A b : Form M r 1} {z : Form M r 2} {X Y W : TangentField M}
open Support.HodgeSquare
variable (g : RiemannianMetric M)

lemma inner_nonneg {v : Mat r} (hv : v ∈ G.lie) : 0 ≤ G.inner v v := by
  by_cases h : v = 0
  · simp [h]
  exact (G.positive _ hv h).le

lemma one_square (b : forms P 1) (x : M) :
    let q := formPair g (fun a b => G.inner a b) (b.val x) (b.val x) x
    0 ≤ q ∧ (q = 0 → b.val x x = 0) := by
  obtain ⟨a,ha⟩ := existsON g x
  let f := L (b.val x) x
  have m (i) : f (a i) ∈ G.lie := (b.property.1.1 x).2 x (P.covers x) _
  have h (i) (_ : i ∈ Finset.univ) := inner_nonneg (G := G) (m i)
  dsimp only
  rw [pair1_eq]
  change 0 ≤ traceMetric g x (fun v w => G.inner (f v) (f w)) ∧
    (traceMetric g x (fun v w => G.inner (f v) (f w)) = 0 → _)
  rw [trace_pair_on G ha f f]
  refine ⟨Finset.sum_nonneg h,fun hz => ?_⟩
  have e : f = 0 := by
    apply a.ext
    intro i
    by_contra hn
    exact (G.positive _ (m i) hn).ne' ((Finset.sum_eq_zero_iff_of_nonneg h).mp hz i (Finset.mem_univ _))
  apply AlternatingMap.ext
  intro v
  rw [zero_apply,show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
  exact DFunLike.congr_fun e (v 0)

lemma two_square (u : forms P 2) (x : M) :
    let q := twoPair g G (u.val x x) (u.val x x)
    0 ≤ q ∧ (q = 0 → u.val x x = 0) := by
  obtain ⟨a,ha⟩ := existsON g x
  have m (i j) : u.val x x ![a i,a j] ∈ G.lie := (u.property.1.1 x).2 x (P.covers x) _
  have h (i j) (_ : j ∈ Finset.univ) := inner_nonneg (G := G) (m i j)
  have h' (i) (_ : i ∈ Finset.univ) := Finset.sum_nonneg (h i)
  dsimp only
  rw [twoPair_on G ha]
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg h'),fun hz => ?_⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg h').mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  apply a.ext_alternating
  intro t _
  rw [two_eval,zero_apply]
  by_contra hn
  exact (G.positive _ (m (t 0) (t 1)) hn).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg (h (t 0))).mp (he _ (Finset.mem_univ _)) _ (Finset.mem_univ _))

theorem exact_coclosed (hc : Closed M) (hC : PrincipalConnection P C)
    (u : forms P 0) (h : codiff g hC (grad hC u) = 0) : grad hC u = 0 := by
  have e (x : M) := grad_pointwise g hC u (grad hC u) x
  simp only [h,pair0_eq,show ∀ x, val0 ((0 : forms P 0).val x) x = 0 from fun _ => rfl,
    map_zero,zero_add] at e
  apply diagonal_zero
  intro x
  apply (one_square g (grad hC u) x).2
  rw [e]
  exact divergence_vanish hc g _ (raised_smooth g isOpen_univ (flux_smooth _ _))
    (fun y => (one_square g (grad hC u) y).1.trans_eq (e y)) x

theorem exact_plus_coclosed (hc : Closed M) (o : Orientation M) (dim : M.dim = 4)
    (hC : PrincipalConnection P C) (b : forms P 1)
    (h : plusAdjoint g o dim hC (dPlus g o dim hC b) = 0) : dPlus g o dim hC b = 0 := by
  let z := dPlus g o dim hC b
  let u : forms P 2 := ⟨z.val,z.property.1⟩
  have he : codiffTwo g hC u = 0 := h
  have e (x : M) : twoPair g G (u.val x x) (u.val x x) =
      Geometry.divergence g (raised g (fluxTwo g b u)) x := by
    have a := curl_pointwise g hC b u x
    rw [he,pair2_eq,pair1_eq] at a
    have h0 (v : Tangent M x) : part ((0 : forms P 1).val x) x v = 0 := rfl
    simp only [h0,map_zero,traceMetric,mul_zero,Finset.sum_const_zero,zero_add] at a
    exact (project_pair G (star_pair (dim := dim) G (star_spec g o dim ((curl hC b).val x x))
      (show SD g o dim (u.val x x) from z.property.2 x x (P.covers x)))).trans a
  suffices h0 : u = 0 from Subtype.ext (congrArg (fun v : forms P 2 => v.val) h0)
  apply diagonal_zero
  intro x
  apply (two_square g u x).2
  rw [e]
  exact divergence_vanish hc g _ (raised_smooth g isOpen_univ (fluxTwo_smooth g b u))
    (fun y => (two_square g u y).1.trans_eq (e y)) x
end IndexGeometry.GEO12.ASD

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD
open Gauge Geometry C601 TensorCalculus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {x : M} {r : ℕ} {G : StructureGroup r}
    {P : Principal M G} {C : M → Form M r 1}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
    {U : Set M} {A b : Form M r 1} {z : Form M r 2} {X Y W : TangentField M}

theorem coexact_closed (hc : Closed M) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (hC : PrincipalConnection P C) (z : plusForms P g o dim)
    (h : dPlus g o dim hC (plusAdjoint g o dim hC z) = 0) : plusAdjoint g o dim hC z = 0 := by
  let b := plusAdjoint g o dim hC z
  let u : forms P 2 := ⟨z.val,z.property.1⟩
  have he : codiffTwo g hC u = b := rfl
  have hb : dPlus g o dim hC (-b) = 0 := by rw [map_neg,show dPlus g o dim hC b = 0 from h,neg_zero]
  have e (x : M) : formPair g (fun a b => G.inner a b) (b.val x) (b.val x) x =
      Geometry.divergence g (raised g (fluxTwo g (-b) u)) x := by
    have a := curl_pointwise g hC (-b) u x
    have p : twoPair g G ((dPlus g o dim hC (-b)).val x x) (u.val x x) =
        twoPair g G ((curl hC (-b)).val x x) (u.val x x) :=
      project_pair G (star_pair (dim := dim) G (star_spec g o dim ((curl hC (-b)).val x x))
        (show SD g o dim (u.val x x) from z.property.2 x x (P.covers x)))
    rw [hb] at p
    have l : twoPair g G ((curl hC (-b)).val x x) (u.val x x) = 0 := by
      rw [← p]
      change twoPair g G 0 (u.val x x) = 0
      simp [twoPair,traceMetric]
    rw [he,pair2_eq,l,pair1_eq] at a
    have h0 (v : Tangent M x) : part ((-b).val x) x v = -part (b.val x) x v := rfl
    rw [pair1_eq]
    simp only [h0,map_neg,LinearMap.neg_apply,traceMetric,mul_neg,Finset.sum_neg_distrib] at a ⊢
    exact (neg_add_eq_zero.mp a.symm)
  apply diagonal_zero
  intro x
  apply (one_square g b x).2
  rw [e]
  exact divergence_vanish hc g _ (raised_smooth g isOpen_univ (fluxTwo_smooth g (-b) u))
    (fun y => (one_square g b y).1.trans_eq (e y)) x

lemma descend_of_sum {V : Type} [AddCommGroup V] [Module ℝ V] {Z R H : Submodule ℝ V}
    (hz : H ≤ Z) (hr : R ≤ Z) (fin : FiniteDimensional ℝ H)
    (exists_rep : ∀ v ∈ Z, ∃ h ∈ H, v - h ∈ R)
    (uniq : ∀ v ∈ H, v ∈ R → v = 0) : Descent Z R H := by
  let := fin
  refine descend hz hr inferInstance ?_
  have e {a : V} {u v : H} (hu : a - u.val ∈ R) (hv : a - v.val ∈ R) : u = v := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply uniq _ (H.sub_mem u.property v.property)
    simpa only [sub_sub_sub_cancel_left] using R.sub_mem hv hu
  rintro ⟨a,b⟩ ha hb
  obtain ⟨u,hu,hau⟩ := exists_rep a ha
  obtain ⟨v,hv,hbv⟩ := exists_rep b hb
  exact ⟨(⟨u,hu⟩,⟨v,hv⟩),⟨hau,hbv⟩,fun _ h => Prod.ext (e h.1 hau) (e h.2 hbv)⟩

section
variable (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)

def combined (hC : PrincipalConnection P C) :
    forms P 1 →ₗ[ℝ] forms P 0 × plusForms P g o dim :=
  (codiff g hC).prod (dPlus g o dim hC)

def combinedAdjoint (hC : PrincipalConnection P C) :
    (forms P 0 × plusForms P g o dim) →ₗ[ℝ] forms P 1 :=
  (grad hC).coprod (plusAdjoint g o dim hC)

def CombinedSplitting (hC : PrincipalConnection P C) : Prop :=
  let B := combined g o dim hC
  let L := combinedAdjoint g o dim hC
  FiniteDimensional ℝ (LinearMap.ker B) ∧ FiniteDimensional ℝ (LinearMap.ker L) ∧
    LinearMap.ker B ⊔ LinearMap.range L = ⊤ ∧ LinearMap.ker L ⊔ LinearMap.range B = ⊤

end

lemma descent_middle (hc : Closed M) (asd : AntiSelfDual P g o dim C)
    (split : CombinedSplitting g o dim asd.1) :
    Descent (LinearMap.ker (dPlus g o dim asd.1)) (LinearMap.range (grad asd.1))
      (LinearMap.ker (dPlus g o dim asd.1) ⊓ LinearMap.ker (codiff g asd.1)) := by
  have eq : LinearMap.ker (dPlus g o dim asd.1) ⊓ LinearMap.ker (codiff g asd.1) =
      LinearMap.ker (combined g o dim asd.1) := by
    apply Submodule.ext
    intro b
    exact ⟨fun h => Prod.ext h.2 h.1,fun h => ⟨congrArg Prod.snd (LinearMap.mem_ker.mp h),
      congrArg Prod.fst (LinearMap.mem_ker.mp h)⟩⟩
  apply descend_of_sum inf_le_left
  · rintro _ ⟨u,rfl⟩
    exact dPlus_grad asd u
  · rw [eq]
    exact split.1
  · intro v hv
    have h : v ∈ LinearMap.ker (combined g o dim asd.1) ⊔
        LinearMap.range (combinedAdjoint g o dim asd.1) := by rw [split.2.2.1]; exact Submodule.mem_top
    obtain ⟨a,ha,_,⟨⟨u,z⟩,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    rw [← eq] at ha
    change dPlus g o dim asd.1 (a + (grad asd.1 u + plusAdjoint g o dim asd.1 z)) = 0 at hv
    rw [map_add,map_add,LinearMap.mem_ker.mp ha.1,dPlus_grad asd,zero_add,zero_add] at hv
    refine ⟨a,ha,u,?_⟩
    change _ = a + (grad asd.1 u + plusAdjoint g o dim asd.1 z) - a
    rw [coexact_closed hc g o dim asd.1 z hv,add_zero,add_sub_cancel_left]
  · rintro _ h ⟨u,rfl⟩
    exact exact_coclosed g hc asd.1 u h.2

lemma descent_last (hc : Closed M) (asd : AntiSelfDual P g o dim C)
    (split : CombinedSplitting g o dim asd.1) :
    Descent ⊤ (LinearMap.range (dPlus g o dim asd.1))
      (LinearMap.ker (plusAdjoint g o dim asd.1)) := by
  apply descend_of_sum le_top le_top
  · let := split.2.1
    let L : LinearMap.ker (plusAdjoint g o dim asd.1) →ₗ[ℝ]
        LinearMap.ker (combinedAdjoint g o dim asd.1) :=
      { toFun := fun z => ⟨(0,z.val),by
          change grad asd.1 0 + plusAdjoint g o dim asd.1 z.val = 0
          rw [map_zero,zero_add,LinearMap.mem_ker.mp z.property]⟩
        map_add' := by intro a b; apply Subtype.ext; exact Prod.ext (zero_add _).symm rfl
        map_smul' := by intro c b; apply Subtype.ext; exact Prod.ext (smul_zero c).symm rfl }
    refine FiniteDimensional.of_injective (V₂ := ↥(LinearMap.ker (combinedAdjoint g o dim asd.1))) L ?_
    intro a b e
    exact Subtype.ext (congrArg (fun z : LinearMap.ker (combinedAdjoint g o dim asd.1) =>
      z.val.2) e)
  · intro z _
    have h : (0,z) ∈ LinearMap.ker (combinedAdjoint g o dim asd.1) ⊔
        LinearMap.range (combined g o dim asd.1) := by rw [split.2.2.2]; exact Submodule.mem_top
    obtain ⟨⟨u,w⟩,hw,_,⟨b,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    change grad asd.1 u + plusAdjoint g o dim asd.1 w = 0 at hw
    have hq := congrArg (dPlus g o dim asd.1) hw
    rw [map_add,dPlus_grad asd,zero_add,map_zero] at hq
    refine ⟨w,coexact_closed hc g o dim asd.1 w hq,b,?_⟩
    have eq : w + dPlus g o dim asd.1 b = z := congrArg Prod.snd e
    rw [← eq,add_sub_cancel_left]
  · rintro _ h ⟨b,rfl⟩
    exact exact_plus_coclosed g hc o dim asd.1 b h

theorem of_combined_splitting
    (split : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (C : M → Form M r 1) (h : AntiSelfDual P g o dim C),
        CombinedSplitting g o dim h.1) : result := by
  intro M hc r G P g o dim C asd
  have h := split hc P g o dim C asd
  exact ⟨forms P 0,forms P 1,plusForms P g o dim,grad asd.1,dPlus g o dim asd.1,
    codiff g asd.1,plusAdjoint g o dim asd.1,sections_forms P 0,sections_forms P 1,
    sections_plus P g o dim,grad_formula asd.1,dPlus_formula g o dim asd.1,
    fun R => ⟨grad_adjoint hc g asd.1 R,dPlus_adjoint g hc o dim asd.1 R⟩,
    dPlus_grad asd,elliptic_symbols hc g o dim asd.1,descent_zero hc g asd.1,
    descent_middle hc asd h,descent_last hc asd h⟩

/-- Symmetry of the inverse Gram matrix allows the derivative direction
and the contracted form argument to be summed in either order. -/
lemma twoTrace_adjointTwo (g : RiemannianMetric M) (A : Form M r 1)
    (z : Form M r 2) (x : M) (w : Tangent M x) :
    twoTrace g A z x (extend x w) = adjointTwo g A z x w := by
  have ht : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  simp only [twoTrace, negativeTrace, adjointTwo, covTwo_eval, covMat, ev, dir, nabla, ext_self]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have symm : (gram g x (basis x))⁻¹ j i = (gram g x (basis x))⁻¹ i j :=
    congrArg (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B i j) ht
  rw [symm]
  congr 1
  abel

lemma plusAdjoint_formula (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (hC : PrincipalConnection P C) (z : plusForms P g o dim)
    (a x : M) (hx : x ∈ P.patch a) (w : Tangent M x) :
    part ((plusAdjoint g o dim hC z).val a) x w = adjointTwo g (C a) (z.val a) x w :=
  (codiffTwo_formula g hC ⟨z.val,z.property.1⟩ a x hx w).trans
    (twoTrace_adjointTwo g (C a) (z.val a) x w)

/-- Realize the combined operator and its formal adjoint on complex bundles,
then descend the smooth two-term Hodge decomposition to real sections. -/
theorem combined_splitting (hc : Closed M) (asd : AntiSelfDual P g o dim C) :
    CombinedSplitting g o dim asd.1 := by
  obtain ⟨E,F,h,k,ρ,ν,J,K,e,j,ell,adj,hJ,hK⟩ :=
    realizeCombined hc P g o dim C asd (forms P 0) (forms P 1) (plusForms P g o dim)
      (grad asd.1) (dPlus g o dim asd.1) (codiff g asd.1) (plusAdjoint g o dim asd.1)
      (sections_forms P 0) (sections_forms P 1) (sections_plus P g o dim)
      (grad_formula asd.1) (dPlus_formula g o dim asd.1)
      (fun R => ⟨grad_adjoint hc g asd.1 R,dPlus_adjoint g hc o dim asd.1 R⟩)
      (dPlus_grad asd) (elliptic_symbols hc g o dim asd.1)
      (plusAdjoint_formula g o dim asd.1)
  exact twoTermHodge hc ρ ν h k J K ell adj (combined g o dim asd.1)
    (combinedAdjoint g o dim asd.1) e.equiv j.equiv e.scale j.scale
    (fun x => e.rotate x.1 x.2) (fun y => j.rotate y.1 y.2)
    (fun x => hJ x.1 x.2) (fun y => hK y.1 y.2)

/-- The ASD deformation complex and its finite-dimensional harmonic representatives. -/
theorem asdComplex : result := by
  apply of_combined_splitting
  intro M hc r G P g o dim C asd
  exact combined_splitting hc asd

end IndexGeometry.GEO12.ASD
