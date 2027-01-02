import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftDifference
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP08.Difference
open Ordered Stable
set_option backward.isDefEq.respectTransparency false
variable {X V : Base}
namespace Comparison
open Extension
variable {r : Rank} {E : Base} {π : E ⟶ Ordered.BG r}
  {J : V ⟶ Ordered.BG r} {z : X ⟶ Ordered.BG r}

/-- At a fixed rank we can use actual comparisons to the reference
family as the second coordinate. -/
structure Reduction (π : E ⟶ Ordered.BG r) (J : V ⟶ Ordered.BG r)
    (z : X ⟶ Ordered.BG r) where
  vector : X ⟶ V
  comparison : Comp π (vector ≫ J)
  good : IsComparison comparison z

def track (l : Lift J z) : Track (l.vector ≫ J) z := ⟨l.path,l.start,l.finish⟩


def Matches (l : Lift J z) (a : Reduction π J z) : Prop :=
  ∃ (h : l.vector = a.vector) (t : Comp π l.path), Transport (track l) t ∧
    incl π ι₀ (b := l.path) (a := a.vector ≫ J)
      (by rw [← h]; exact l.start) ≫ t = a.comparison


def CylinderRel (a b : Reduction π J z) : Prop :=
  ∃ (d : Reduction π J (fst X Δ[1] ≫ z)) (h : ι₀ ≫ d.vector = a.vector)
    (k : ι₁ ≫ d.vector = b.vector),
    incl π ι₀ (a := a.vector ≫ J) (b := d.vector ≫ J) (by rw [← Category.assoc,h]) ≫ d.comparison = a.comparison ∧
    incl π ι₁ (a := b.vector ≫ J) (b := d.vector ≫ J) (by rw [← Category.assoc,k]) ≫ d.comparison = b.comparison

def ClassesSpec : Prop :=
  ∀ {X V E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}, Universal π →
    ∀ (J : V ⟶ Ordered.BG r) (z : X ⟶ Ordered.BG r),
    ∃ e : LClasses J z ≃ Quot (CylinderRel (π := π) (J := J) (z := z)),
      ∀ l a, Matches l a → e (Quot.mk _ l) = Quot.mk _ a
end Comparison
end IndexGeometry.TOP08.Difference
namespace IndexGeometry.TOP08.Difference.Whitney
open JointTopology.Bundles JointTopology.Bundles.Grass Frames Grass.Charts Grass.Schubert
open scoped InnerProductSpace unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {r N : ℕ}
abbrev Seq := ℕ → ℝ
abbrev Pl (r N : ℕ) := Plane ℝ r (↑N)

noncomputable def weave : (Seq × Seq) →ₗ[ℝ] Seq where
  toFun p i := if i % 2 = 0 then p.1 (i/2) else p.2 (i/2)
  map_add' := by intro a b; funext i; dsimp; split <;> rfl
  map_smul' := by intro a b; funext i; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> rfl

noncomputable def sub (w : Pl r N) := sectionSpace N w.space

noncomputable def splitMap (w : Pl r N) : Std ℝ N →ₗ[ℝ] Seq :=
  weave.comp (((pad N).comp ((sub w).starProjection.toLinearMap.comp eu.toLinearMap)).prod
    ((pad N).comp ((sub w)ᗮ.starProjection.toLinearMap.comp eu.toLinearMap)))

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open Ordered Stable Stable.Suspension

def ComplementSpec : Prop :=
  ∀ {X : Base} {U : RealTower} [X.Finite] (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U) (lower : ℕ),
    ∃ (m n : ℕ) (v : X ⟶ (vectorStages U).obj m) (b : X ⟶ (vectorStages U).obj n)
      (d : X ⟶ (vectorStages U).obj (m+n+3)) (w : C(↥|X|, Pl (m+3) (m+n+3+3))),
      lower ≤ m ∧ lower ≤ n ∧ Even (m+3) ∧ Even (n+3) ∧
      v ≫ stageMap U m = a ∧ (∀ x, (w x).space = spaceAt (U := U) v x) ∧
      (∀ x, spaceAt (U := U) b x = (sub (w x))ᗮ.map (pad _)) ∧
      (∀ x, spaceAt (U := U) d x = LinearMap.range (splitMap (w x))) ∧
      Nonempty (SSet.Homotopy (stdSimplex.isTerminalObj₀.from X ≫ p) (d ≫ stageMap U (m+n+3))) ∧
      SumClass a (b ≫ stageMap U n) (stdSimplex.isTerminalObj₀.from X ≫ p)
end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Join
open scoped unitInterval Topology InnerProductSpace
open NormedSpace Filter WithLp
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [TopologicalSpace B]
  {E F G D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def total (S : B → Submodule ℝ E) : Set (B × E) := {p | p.2 ∈ S p.1}
def unit (S : B → Submodule ℝ E) : Set (B × E) := {p | p.2 ∈ S p.1 ∧ ‖p.2‖ = 1}

/-- The values away from the subspaces are immaterial. Positive homogeneity
and norm preservation realize unreduced join by the direct sum formula. -/
structure Radial (S : B → Submodule ℝ E) (T : B → Submodule ℝ F) where
  act : B → E → F
  mem : ∀ x u, u ∈ S x → act x u ∈ T x
  length : ∀ x u, u ∈ S x → ‖act x u‖ = ‖u‖
  scale : ∀ x u, u ∈ S x → ∀ c : ℝ, 0 ≤ c → act x (c • u) = c • act x u
  cont : ContinuousOn (fun p : B × E => act p.1 p.2) (total S)

variable {S : B → Submodule ℝ E} {T : B → Submodule ℝ F} {U : B → Submodule ℝ G}

namespace Radial

def onUnit (a : Radial S T) : C(↥(unit S),↥(unit T)) where
  toFun p := ⟨(p.val.1,a.act p.val.1 p.val.2),
    a.mem _ _ p.property.1,(a.length _ _ p.property.1).trans p.property.2⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (a.cont.comp_continuous continuous_subtype_val (fun p => p.property.1))).subtype_mk _

def id (S : B → Submodule ℝ E) : Radial S S :=
  ⟨fun _ u => u,fun _ _ h => h,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,continuous_snd.continuousOn⟩

def comp (b : Radial T U) (a : Radial S T) : Radial S U where
  act x u := b.act x (a.act x u)
  mem x u h := b.mem _ _ (a.mem x u h)
  length x u h := (b.length _ _ (a.mem x u h)).trans (a.length x u h)
  scale x u h c hc := by rw [a.scale x u h c hc,b.scale _ _ (a.mem x u h) c hc]
  cont := b.cont.comp (continuous_fst.continuousOn.prodMk a.cont) (fun _ h => a.mem _ _ h)

end Radial

abbrev SumSpace (E F : Type*) := WithLp 2 (E × F)
def sum (S : B → Submodule ℝ E) (T : B → Submodule ℝ F) : B → Submodule ℝ (SumSpace E F) :=
  fun x => ((S x).prod (T x)).comap (WithLp.linearEquiv 2 ℝ _).toLinearMap
def param (S : B → Submodule ℝ E) : I × B → Submodule ℝ E := fun p => S p.2

namespace Radial
variable {W : B → Submodule ℝ D}

def join (a : Radial S T) (b : Radial U W) : Radial (sum S U) (sum T W) where
  act x v := toLp 2 (a.act x v.fst,b.act x v.snd)
  mem x v h := ⟨a.mem _ _ h.1,b.mem _ _ h.2⟩
  length x v h := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
    simp only [toLp_fst,toLp_snd,a.length x v.fst h.1,b.length x v.snd h.2]
  scale x v h c hc := by
    rw [smul_fst,smul_snd,a.scale x v.fst h.1 c hc,b.scale x v.snd h.2 c hc]; rfl
  cont := by
    have l : Continuous (fun p : B × SumSpace E G => (p.1,p.2.fst)) := by fun_prop
    have r : Continuous (fun p : B × SumSpace E G => (p.1,p.2.snd)) := by fun_prop
    have hl := a.cont.comp l.continuousOn (show Set.MapsTo _ (total (sum S U)) _ from fun _ h => h.1)
    have hr := b.cont.comp r.continuousOn (show Set.MapsTo _ (total (sum S U)) _ from fun _ h => h.2)
    exact (prod_continuous_toLp 2 _ _).comp_continuousOn (hl.prodMk hr)

def fixed (a : Radial S T) : Radial (param S) (param T) where
  act p u := a.act p.2 u
  mem _ _ h := a.mem _ _ h
  length _ _ h := a.length _ _ h
  scale _ _ h := a.scale _ _ h
  cont := a.cont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn (fun _ h => h)

/-- A homotopy over the base, including continuity on the whole parameter family. -/
def Deforms (a b : Radial S T) : Prop :=
  ∃ H : Radial (param S) (param T),
    (∀ x u, u ∈ S x → H.act (0,x) u = a.act x u) ∧
    (∀ x u, u ∈ S x → H.act (1,x) u = b.act x u)

def Inverse (a : Radial S T) (b : Radial T S) : Prop :=
  Deforms (b.comp a) (id S) ∧ Deforms (a.comp b) (id T)

end Radial

section Cancellation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : B → Submodule ℝ V}

def full (B V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : B → Submodule ℝ V :=
  fun _ => ⊤

def perp (N : B → Submodule ℝ V) : B → Submodule ℝ V := fun x => (N x)ᗮ

omit [TopologicalSpace B] in
lemma norm_pair {x : B} {u w : V} (hu : u ∈ N x) (hw : w ∈ perp N x) :
    ‖u+w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 :=
  by simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real ((Submodule.mem_orthogonal _ _).mp hw u hu)

def trivialize (N : B → Submodule ℝ V) : Radial (sum N (perp N)) (full B V) where
  act _ p := p.fst + p.snd
  mem _ _ _ := trivial
  length x p hp := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2]
    exact norm_pair (N := N) (x := x) hp.1 hp.2
  scale _ _ _ _ _ := by rw [smul_fst,smul_snd,smul_add]
  cont := by apply Continuous.continuousOn; fun_prop

def subtract (f : Radial S N) : Radial (sum S (perp N)) (full B V) :=
  (trivialize N).comp (f.join (.id (perp N)))

def restore (N : B → Submodule ℝ V) (g : Radial S T) :
    Radial (sum S N) (sum T N) := g.join (.id N)

def lastPair (S : B → Submodule ℝ E) (N : B → Submodule ℝ V) :
    Radial (sum (sum S N) (perp N)) (sum S (full B V)) where
  act _ p := toLp 2 (p.fst.fst,p.fst.snd + p.snd)
  mem _ _ h := ⟨h.1.1,trivial⟩
  length x p hp := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2,
      toLp_fst,toLp_snd,prod_norm_sq_eq_of_L2,add_assoc]
    exact congrArg (‖p.fst.fst‖^2 + ·) (norm_pair (N := N) (x := x) (u := p.fst.snd) (w := p.snd) hp.1.2 hp.2)
  scale _ _ _ _ _ := by simp only [smul_fst,smul_snd,← toLp_smul,Prod.smul_mk,smul_add]
  cont := by apply Continuous.continuousOn; fun_prop

def cancelLast (g : Radial S T) (N : B → Submodule ℝ V) :
    Radial (sum (sum S N) (perp N)) (sum T (full B V)) :=
  (lastPair T N).comp ((restore N g).join (.id (perp N)))

def signed (S : B → Submodule ℝ E) (N : B → Submodule ℝ V) :
    Radial (sum (sum S (perp N)) N) (sum (full B V) S) where
  act _ p := toLp 2 (-p.snd + p.fst.snd,p.fst.fst)
  mem _ _ h := ⟨trivial,h.1.1⟩
  length x p hp := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2,
      prod_norm_sq_eq_of_L2]
    change ‖-p.snd + p.fst.snd‖^2 + ‖p.fst.fst‖^2 = _
    rw [norm_pair (N := N) (x := x) (u := -p.snd) (w := p.fst.snd) ((N x).neg_mem hp.2) hp.1.2,norm_neg]
    ring
  scale _ _ _ _ _ := by simp only [smul_fst,smul_snd,← toLp_smul,Prod.smul_mk,smul_add,smul_neg]
  cont := by apply Continuous.continuousOn; fun_prop

/-- Bundle isometries on the indicated summands. We keep formulas on
the ambient spaces, with both inverse equations on the subbundles. -/
structure LinearIdentification (f : Radial S T) where
  linear : ∀ x : B, ∀ u v : E, ∀ c : ℝ,
    f.act x (u + c • v) = f.act x u + c • f.act x v
  back : B → F → E
  continuous : Continuous (fun p : B × F => back p.1 p.2)
  into : ∀ x u, u ∈ T x → back x u ∈ S x
  left : ∀ x u, u ∈ S x → back x (f.act x u) = u
  right : ∀ x u, u ∈ T x → f.act x (back x u) = u

namespace LinearIdentification
variable {f : Radial S T}

def inverse (e : LinearIdentification f) : Radial T S where
  act := e.back
  mem := e.into
  cont := e.continuous.continuousOn
  length x u hu := by
    rw [← f.length _ _ (e.into x u hu),e.right x u hu]
  scale x u hu c hc := by
    have h := e.left x _ ((S x).smul_mem c (e.into x u hu))
    rw [f.scale _ _ (e.into x u hu) _ hc,e.right x u hu] at h
    exact h

end LinearIdentification

variable [FiniteDimensional ℝ V]
def ContinuousProjection (N : B → Submodule ℝ V) : Prop :=
  Continuous (fun p : B × V => (N p.1).starProjection p.2)

end Cancellation
end IndexGeometry.TOP08.Difference.Join
namespace IndexGeometry.TOP08.Difference.Whitney
open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
open CategoryTheory Limits SSet Ordered Stable Stable.UnitSphere
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
variable {A : TopCat.{1}} {X : Base} {U : RealTower} {m N : ℕ}

lemma pad_square (u : Euc ℝ N) : square (pad N u) = ‖u‖^2 := by
  have hs : square (pad N u) = ∑ i : Fin N, (pad N u i.val)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => pad N u i ^ 2) N]
    apply tsum_eq_sum
    intro i hi
    rw [pad_mem u i (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)),zero_pow (by decide : 2 ≠ 0)]
  rw [hs,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : pad N u i.val = u i := congrArg (fun q : Euc ℝ N => q i) (clip_pad u)
  rw [e,Real.norm_eq_abs,sq_abs]

def normalField (w : C(A,Pl (m+3) N)) := fun x : A => sub (w x)

abbrev SphereTotal (w : C(A,Pl (m+3) N)) := TopCat.of ↥(Join.unit (normalField w))
def projection (w : C(A,Pl (m+3) N)) : SphereTotal w ⟶ A :=
  TopCat.ofHom ⟨fun p => p.val.1,continuous_subtype_val.fst⟩

def sphereMap (v : A ⟶ PlaneSpace m) (w : C(A,Pl (m+3) N))
    (hw : ∀ x, (w x).space = (v x).down.space) : SphereTotal w ⟶ UnitSphere.Total m :=
  TopCat.ofHom ⟨fun p => ULift.up ⟨((v p.val.1).down,pad N p.val.2),
    by rw [← hw]; exact p.property.1,
    by rw [pad_square,p.property.2,one_pow]⟩,
    continuous_uliftUp.comp (((continuous_uliftDown.comp
      (v.hom.continuous.comp continuous_subtype_val.fst)).prodMk
      ((pad (K := ℝ) N).continuous_of_finiteDimensional.comp continuous_subtype_val.snd)).subtype_mk _)⟩

end IndexGeometry.TOP08.Difference.Whitney
namespace IndexGeometry.TOP08.Difference.Sampling
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open Ordered (Base Rank)
open Extension SphereSpec
open scoped Simplicial unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {B : Base} {E F G : TopCat.{1}} {p : E ⟶ |B|} {q : F ⟶ |B|} {r : G ⟶ |B|}

def sampleMap (f : E ⟶ F) (h : f ≫ q = p) : SphereSpec.total p ⟶ SphereSpec.total q :=
  pullback.lift (SphereSpec.proj p) (SphereSpec.ev p ≫ TopCat.toSSet.map f) (by
    rw [Category.assoc,← TopCat.toSSet.map_comp,h]
    exact pullback.condition)

end IndexGeometry.TOP08.Difference.Sampling
namespace IndexGeometry.TOP08.Difference.Whitney
open CategoryTheory Limits SSet Ordered Extension Sampling Join
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
variable {B : Base} {m n l N M L : ℕ}
  {w : C(↥|B|,Pl (m+3) N)} {v : C(↥|B|,Pl (n+3) M)} {u : C(↥|B|,Pl (l+3) L)}

abbrev FamilyMap (w : C(↥|B|,Pl (m+3) N)) (v : C(↥|B|,Pl (n+3) M)) :=
  Radial (normalField w) (normalField v)
abbrev singularTotal (w : C(↥|B|,Pl (m+3) N)) := SphereSpec.total (projection w)
abbrev singularProj (w : C(↥|B|,Pl (m+3) N)) := SphereSpec.proj (projection w)

def realizeMap (a : FamilyMap w v) : singularTotal w ⟶ singularTotal v :=
  sampleMap (TopCat.ofHom (X := SphereTotal w) (Y := SphereTotal v) a.onUnit)
    (rfl : _ ≫ projection v = projection w)

end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Comparison
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open Ordered Extension
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {B X Y E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
  {f g : B ⟶ Ordered.BG r} {p : X ⟶ B} {q : Y ⟶ B} {i : X ⟶ E} {j : Y ⟶ E}

def encode (P : IsPullback p i f π) (j : Y ⟶ E) (a : X ⟶ Y) : Comp π f :=
  P.isoPullback.inv ≫ a ≫ j

end IndexGeometry.TOP08.Difference.Comparison

namespace IndexGeometry.TOP08.Difference.Comparison
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open Ordered Extension Stable Whitney
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
variable {B E V : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
  {J : V ⟶ Ordered.BG r} {z : B ⟶ Ordered.BG r} {v : B ⟶ V}

structure Model (π : E ⟶ Ordered.BG r) (f : B ⟶ Ordered.BG r) where
  n : ℕ
  N : ℕ
  field : C(↥|B|,Pl (n+3) N)
  into : singularTotal field ⟶ E
  cart : IsPullback (singularProj field) into f π

namespace Model
variable {y : B ⟶ Ordered.BG r} (P : Model π y) (S₀ : Model π (v ≫ J)) (Q : Model π z)

abbrev Maps := FamilyMap P.field Q.field

end Model
end IndexGeometry.TOP08.Difference.Comparison

namespace IndexGeometry.TOP08.Difference
open Ordered Extension Stable Whitney JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
namespace Geometry

variable {B : Base} {m n : ℕ} {U : RealTower}
abbrev Stage (U : RealTower) (m : ℕ) := (vectorStages U).obj m

/-- A comparison at a single rank with independent finite supports. -/
structure Pair (U : RealTower) (y : B ⟶ Stage U n) where
  source : B ⟶ Stage U n
  N : ℕ
  M : ℕ
  left : C(↥|B|,Pl (n+3) N)
  right : C(↥|B|,Pl (n+3) M)
  src : ∀ x, (left x).space = spaceAt (U := U) source x
  dst : ∀ x, (right x).space = spaceAt (U := U) y x
  map : FamilyMap left right
  equiv : ∃ b : FamilyMap right left, map.Inverse b

variable {y : B ⟶ Stage U n}
def Pair.act (a : Pair U y) (x : |B|) (z : Whitney.Seq) : Whitney.Seq :=
  pad a.M (a.map.act x (clip a.N z))

def Same (a b : Pair U y) : Prop :=
  a.source = b.source ∧ ∀ x z, z ∈ spaceAt (U := U) a.source x → a.act x z = b.act x z

def Boundary (c : Pair U (fst B Δ[1] ≫ y)) (i : B ⟶ B ⊗ Δ[1]) (a : Pair U y) : Prop :=
  i ≫ c.source = a.source ∧ ∀ x z, z ∈ spaceAt (U := U) a.source x →
    c.act (SSet.toTop.map i x) z = a.act x z

def later (U : RealTower) (v : B ⟶ Stage U m) (h : m ≤ n) : B ⟶ Stage U n :=
  v ≫ (vectorStages U).map (homOfLE h)

structure Rep (U : RealTower) (v : B ⟶ Stage U m) where
  rank : ℕ
  le : m ≤ rank
  data : Pair U (later U v le)

variable {v : B ⟶ Stage U m}
/-- Stabilization inserts a new, unchanged coordinate before the old coordinates. -/
def Suspends (a b : Rep U v) : Prop :=
  b.rank = a.rank + 1 ∧
    HEq b.data.source (a.data.source ≫ nextMap (vectorStages U) a.rank) ∧
    ∀ x z, z ∈ spaceAt (U := U) b.data.source x →
      b.data.act x z 0 = z 0 ∧
      ∀ i, b.data.act x z (i+1) = a.data.act x (fun j => z (j+1)) i

def Step (p q : Rep U v) : Prop :=
  (∃ (n : ℕ) (h : m ≤ n) (a b : Pair U (later U v h)),
    p = ⟨n,h,a⟩ ∧ q = ⟨n,h,b⟩ ∧
      (Same a b ∨ ∃ c : Pair U (fst B Δ[1] ≫ later U v h), Boundary c ι₀ a ∧ Boundary c ι₁ b)) ∨
  Suspends p q

abbrev Classes (U : RealTower) (v : B ⟶ Stage U m) := Quot (Step (U := U) (v := v))

def identityAt (U : RealTower) (v : B ⟶ Stage U m) {N : ℕ} (w : C(↥|B|,Pl (m+3) N))
    (hw : ∀ x, (w x).space = spaceAt (U := U) v x) : Classes U v :=
  Quot.mk _ ⟨m,le_rfl,⟨v,N,N,w,w,hw,by
    unfold later
    rw [show homOfLE (le_refl m) = 𝟙 m from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,Category.comp_id]
    exact hw, Join.Radial.id _,⟨Join.Radial.id _,by
      have e : Join.Radial.Deforms ((Join.Radial.id (normalField w)).comp (.id _)) (.id _) :=
        ⟨(Join.Radial.id _).fixed,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
      exact ⟨e,e⟩⟩⟩⟩

def VectorRel (a b : B ⟶ BO U) : Prop := Nonempty (SSet.Homotopy a b)
abbrev Vectors (U : RealTower) (B : Base) := Quot (VectorRel (B := B) (U := U))
def Rep.vector (a : Rep U v) : B ⟶ BO U := a.data.source ≫ stageMap U a.rank

def HasVector (q : Classes U v) (u : B ⟶ BO U) : Prop :=
  ∃ a : Rep U v, Quot.mk _ a = q ∧ (Quot.mk VectorRel a.vector : Vectors U B) = Quot.mk _ u

def IsIdentity (q : Classes U v) : Prop :=
  ∃ (N : ℕ) (w : C(↥|B|,Pl (m+3) N)) (hw : ∀ x, (w x).space = spaceAt (U := U) v x),
    identityAt U v w hw = q

def VectorSpec : Prop :=
  ∀ {B : Base} {m : ℕ} (U : RealTower) (v : B ⟶ Stage U m),
    ∃ f : Classes U v → Vectors U B, ∀ a : Rep U v, f (Quot.mk _ a) = Quot.mk _ a.vector

def IdentitySpec : Prop :=
  ∀ {B : Base} [B.Finite] {m : ℕ} (U : RealTower) (v : B ⟶ Stage U m),
    ∃ q : Classes U v, ∀ {N : ℕ} (w : C(↥|B|,Pl (m+3) N))
      (hw : ∀ x, (w x).space = spaceAt (U := U) v x), identityAt U v w hw = q
end Geometry

namespace Comparison
def EncodeSpec : Prop :=
  ∀ {B X Y E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
    {f g : B ⟶ Ordered.BG r} {p : X ⟶ B} {q : Y ⟶ B} {i : X ⟶ E} {j : Y ⟶ E}
    (P : IsPullback p i f π) (Q : IsPullback q j g π)
    (a : X ⟶ Y), a ≫ q = p →
    (Fibrewise (𝟙 B) p q a ↔ IsComparison (encode P j a) g)

def ReflectionSpec : Prop :=
  ∀ {B E : Base} [B.Finite] {r : Rank} {π : E ⟶ Ordered.BG r}
    {y z : B ⟶ Ordered.BG r} (P : Model π y) (Q : Model π z) (a b : P.Maps Q),
    OverHomotopy (pullback.fst y π ≫ z) π
      (encode P.cart Q.into (realizeMap a)) (encode P.cart Q.into (realizeMap b)) ↔ a.Deforms b

def NormalSpec : Prop :=
  ∀ {B E V : Base} [B.Finite] {r : Rank} {π : E ⟶ Ordered.BG r}
    {J : V ⟶ Ordered.BG r} {z : B ⟶ Ordered.BG r}, Universal π →
    ∀ (l : Lift J z) (S : Model π (l.vector ≫ J)) (Q : Model π z),
    ∃ (a : S.Maps Q) (b : Q.Maps S), a.Inverse b ∧
      ∃ (h : IsComparison (encode S.cart Q.into (realizeMap a)) z) (k : Lift J z),
        k.vector = l.vector ∧ Matches k ⟨l.vector,_,h⟩ ∧
        (Quot.mk Connects l : LClasses J z) = Quot.mk _ k
end Comparison

namespace Whitney
open Stable.UnitSphere
def PullbackSpec : Prop :=
  ∀ {X E : Base} {U : RealTower} {m N : ℕ} {π : E ⟶ sphereStage m}
    {f : (vectorStages U).obj m ⟶ sphereStage m} {i : TopCat.toSSet.obj (Total m) ⟶ E}
    (H : IsPullback (sing m) i f π) (v : X ⟶ (vectorStages U).obj m)
    (w : C(↥|X|,Pl (m+3) N)) (hw : ∀ x, (w x).space = spaceAt (U := U) v x),
    IsPullback (SphereSpec.proj (projection w))
      ((SphereSpec.ev (projection w) ≫ TopCat.toSSet.map
        (sphereMap (Suspension.adj (X := PlaneSpace m) v) w hw)) ≫ i)
      (v ≫ f) π

def SupportSpec : Prop :=
  ∀ {X : Base} [X.Finite] {U : RealTower} {m : ℕ} (v : X ⟶ (vectorStages U).obj m),
    ∃ L : ℕ, ∀ N ≥ L, ∃ w : C(↥|X|, Pl (m+3) N),
      ∀ x, (w x).space = spaceAt (U := U) v x

def PaddingSpec : Prop :=
  ∀ {B : Base} {m N M : ℕ} (w : C(↥|B|,Pl (m+3) N)) (v : C(↥|B|,Pl (m+3) M)),
    (∀ x, (w x).space = (v x).space) →
    ∃ (a : FamilyMap w v) (e : Join.LinearIdentification a),
      a.Inverse e.inverse ∧ ∀ x u, u ∈ normalField w x → pad M (a.act x u) = pad N u

def SphereSpecProp : Prop :=
  ∀ {B : Base} [B.Finite] {m N : ℕ} (w : C(↥|B|,Pl (m+3) N)),
    SphereSpec.Spherical ⟨m+3,by omega⟩ (projection w)

def DeformSpec : Prop :=
  ∀ {B : Base} [B.Finite] {m n N M : ℕ}
    {w : C(↥|B|,Pl (m+3) N)} {v : C(↥|B|,Pl (n+3) M)} (a b : FamilyMap w v),
    OverHomotopy (singularProj w) (singularProj v) (realizeMap a) (realizeMap b) ↔ a.Deforms b

def LiftSpec : Prop :=
  ∀ {B : Base} [B.Finite] {m n N M : ℕ}
    {w : C(↥|B|,Pl (m+3) N)} {v : C(↥|B|,Pl (n+3) M)} (g : singularTotal w ⟶ singularTotal v),
    Fibrewise (𝟙 B) (singularProj w) (singularProj v) g →
    ∃ (a : FamilyMap w v) (b : FamilyMap v w), a.Inverse b ∧
      OverHomotopy (singularProj w) (singularProj v) g (realizeMap a)
end Whitney

namespace Sampling
open SphereSpec
def SamplingSpec : Prop :=
  ∀ {B : Base} [B.Finite] {E F : TopCat.{1}} {p : E ⟶ |B|} {q : F ⟶ |B|}
    {n : Rank}, Spherical n p → HLP q →
    (∀ (g : SphereSpec.total p ⟶ SphereSpec.total q), g ≫ SphereSpec.proj q = SphereSpec.proj p →
      ∃ (f : E ⟶ F) (h : f ≫ q = p), OverHomotopy (SphereSpec.proj p) (SphereSpec.proj q) g (sampleMap f h)) ∧
    ∀ (a b : E ⟶ F) (ha : a ≫ q = p) (hb : b ≫ q = p),
      OverHomotopy (SphereSpec.proj p) (SphereSpec.proj q) (sampleMap a ha) (sampleMap b hb) ↔
        ∃ H : a.hom.Homotopy b.hom, ∀ z, q (H z) = p z.2
end Sampling

namespace Join
def CancellationSpec : Prop :=
  ∀ {B : Type*} [TopologicalSpace B] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : B → Submodule ℝ E)
    (T : B → Submodule ℝ F) (N : B → Submodule ℝ V), ContinuousProjection N →
    Nonempty (LinearIdentification (lastPair S N)) ∧ Nonempty (LinearIdentification (signed S N)) ∧
    (∃ t : LinearIdentification (trivialize N), ∀ (f : Radial S N) (g : Radial N S), f.Inverse g →
      (subtract f).Inverse ((g.join (.id (perp N))).comp t.inverse)) ∧
    (∀ (g : Radial S T) (x : B) (p : SumSpace (SumSpace E V) V),
      (cancelLast g N).act x p = (g.join (.id (full B V))).act x ((lastPair S N).act x p)) ∧
    ∀ f : Radial S N, Radial.Deforms (restore N (subtract f))
      (((Radial.id (full B V)).join f).comp (signed S N))
end Join
end IndexGeometry.TOP08.Difference
