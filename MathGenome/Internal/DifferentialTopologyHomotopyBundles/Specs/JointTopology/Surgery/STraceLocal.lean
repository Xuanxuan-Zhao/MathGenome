import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_2

noncomputable section
namespace JointTopology.Surgery
open HandleData Topology Set SmoothManifolds ModelData
open Filter hiding join
universe u
variable {d k q : ℕ} {L : Closed.{u} d}
open SurgeryData TopologicalSpace Corners RimData
open scoped ContDiff

structure Joined {X : Type u} [TopologicalSpace X] (a : Wall k q → X) where
  Z : Type u
  [top : TopologicalSpace Z]
  compact : CompactSpace Z
  sep : T2Space Z
  count : SecondCountableTopology Z
  old : X → Z
  block : Handle k q → Z
  left : IsEmbedding old
  right : IsEmbedding block
  meet : ∀ x p, old x = block p ↔ ∃ z, a z = x ∧ wall z = p
  quotient : IsQuotientMap (Sum.elim old block)

attribute [instance] Joined.top

def topFoot (a : Framing L k q) (z : Wall k q) : L.X × unitInterval := (a.a z,1)

namespace Joined
variable {a : Framing L k q} (P : Joined (topFoot a))

def topKeep (x : complement a) : P.Z := P.old (x.val,1)
def topInsert (x : Wall q k) : P.Z := P.block (free x)
def bottom (x : L.X) : P.Z := P.old (x,0)
def outgoing : Set P.Z := range P.topKeep ∪ range P.topInsert

def keep (x : complement a) : P.outgoing := ⟨P.topKeep x,Or.inl (mem_range_self _)⟩
def insert (x : Wall q k) : P.outgoing := ⟨P.topInsert x,Or.inr (mem_range_self _)⟩

end Joined

namespace TraceCharts
open HandleData
variable {r R : ℝ}

abbrev Ball (k : ℕ) (R : ℝ) := {x : V k // ‖x‖ ≤ R}
abbrev Half (r : ℝ) := Ico (0 : ℝ) r
abbrev Both (r : ℝ) := Ioo (-r) r

variable {T : Set ℝ}
def polar (bd : ∀ t ∈ T, 0 < 1 - t ∧ 1 - t ≤ R) (p : HandleData.Sphere k × T) : Ball k R :=
  ⟨(1 - p.2.val) • p.1.val, by
    have h := bd _ p.2.property
    rw [norm_smul,Real.norm_eq_abs,p.1.property,mul_one]
    rw [abs_of_pos h.1]; exact h.2⟩

lemma halfBound (hr : r < 1) : ∀ t ∈ Half r, 0 < 1 - t ∧ 1 - t ≤ 1 :=
  fun _ h => ⟨sub_pos.mpr (h.2.trans hr),sub_le_self _ h.1⟩

lemma bothBound (hr : r < 1) (hR : 1 + r < R) :
    ∀ t ∈ Both r, 0 < 1 - t ∧ 1 - t ≤ R :=
  fun _ h => ⟨sub_pos.mpr (h.2.trans hr),by linarith [h.1]⟩

def height (hr : r < 1) (t : Half r) : unitInterval :=
  ⟨1 - t.val,(halfBound hr _ t.property).1.le,(halfBound hr _ t.property).2⟩

def leftSplit : (Rim k q × leftHalf r) ≃ₜ
    (HandleData.Sphere k × (HandleData.Sphere q × Both r)) × Half r where
  toFun p := ((p.1.1,p.1.2,⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩),
    ⟨p.2.val.1,p.2.property.2,(abs_lt.mp p.2.property.1.1).2⟩)
  invFun p := ((p.1.1,p.1.2.1),⟨(p.2.val,p.1.2.2.val),
    ⟨by rw [abs_of_nonneg p.2.property.1]; exact p.2.property.2,
      abs_lt.mpr p.1.2.2.property⟩,p.2.property.1⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rightSplit : (Rim k q × quadrant r) ≃ₜ
    (HandleData.Sphere k × Half r) × (HandleData.Sphere q × Half r) where
  toFun p := ((p.1.1,⟨-p.2.val.1,neg_nonneg.mpr p.2.property.2.1,
    by simpa using neg_lt_neg (abs_lt.mp p.2.property.1.1).1⟩),
    (p.1.2,⟨p.2.val.2,p.2.property.2.2,(abs_lt.mp p.2.property.1.2).2⟩))
  invFun p := ((p.1.1,p.2.1),⟨(-p.1.2.val,p.2.2.val),
    ⟨by rw [abs_neg,abs_of_nonneg p.1.2.property.1]; exact p.1.2.property.2,
     by rw [abs_of_nonneg p.2.2.property.1]; exact p.2.2.property.2⟩,
      neg_nonpos.mpr p.1.2.property.1,p.2.2.property.1⟩)
  left_inv _ := Prod.ext rfl (Subtype.ext (Prod.ext (neg_neg _) rfl))
  right_inv _ := Prod.ext (Prod.ext rfl (Subtype.ext (neg_neg _))) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stripPoint (hr : r < 1) (hR : 1+r < R) (p : Rim k q × leftHalf r) : Wide k q R :=
  (p.1.1,polar (bothBound hr hR) (leftSplit p).1.2)

def left (hr : r < 1) (hR : 1+r < R) (b : Wide k q R → L.X) (p : Rim k q × leftHalf r) :
    L.X × unitInterval := (b (stripPoint hr hR p),height hr (leftSplit p).2)

def right (hr : r < 1) (p : Rim k q × quadrant r) : Handle k q :=
  (polar (halfBound hr) (rightSplit p).1, polar (halfBound hr) (rightSplit p).2)

def il (p : leftHalf r) : angle r := ⟨p.val,p.property.1,Or.inl p.property.2⟩
def ir (p : quadrant r) : angle r := ⟨p.val,p.property.1,Or.inr p.property.2.2⟩

def toWall (hr : r < 1) (p : Rim k q × quadrant r) : Wall k q := (p.1.1,(right hr p).2)

variable {a : Framing L k q} (P : Joined (topFoot a))

structure Corner (P : Joined (topFoot a)) where
  R : ℝ
  r : ℝ
  large : 1 < R
  pos : 0 < r
  small : r < 1
  bound : 1 + r < R
  b : Wide k q R → L.X
  full : Full L b
  agrees : ∀ z, b (includeWall large z) = a.a z
  opens : IsOpen (b '' {p | ‖p.2.val‖ < R})
  sides : ∀ p, (b p ∈ complement a ↔ 1 ≤ ‖p.2.val‖) ∧
        (b p ∈ range a.a ↔ ‖p.2.val‖ ≤ 1)
  j : Rim k q × angle r → P.Z
  patch : IsOpenEmbedding j
  old : ∀ x : Rim k q × leftHalf r, j (x.1,il x.2) = P.old (left (L := L) small bound b x)
  block : ∀ y : Rim k q × quadrant r, j (y.1,ir y.2) = P.block (right small y)

def plus (t : Half r) : Both r :=
  ⟨t.val,by linarith [t.property.1,t.property.2],t.property.2⟩
def minus (t : Half r) : Both r :=
  ⟨-t.val,neg_lt_neg t.property.2,by linarith [t.property.1,t.property.2]⟩

variable {U : Set (Wall k q)}

def cylinderBand (a : Framing L k q) (hr : r < 1) (p : U × Half r) : L.X × unitInterval :=
  (a.a p.1.val,height hr p.2)
def diskBand (hr : r < 1) (p : U × Half r) : Handle k q :=
  (polar (halfBound hr) (p.1.val.1,p.2),p.1.val.2)

section Plots
open scoped ContDiff
variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Good (x : s) (f : s → E) : Prop := ambient id s f x

abbrev cyl (L : Closed.{u} d) : Plots (L.X × unitInterval) :=
  pair (charts L.smooth) (ambient Subtype.val)

def halfPlots (U : Set (Wall k q)) (r : ℝ) : Plots (U × Half r) :=
  ambient (fun p => (p.1.val.1.val,p.1.val.2.val,p.2.val))

end Plots

def inside (k q : ℕ) (s : ℝ) : Set (Wall k q) := {p | ‖p.2.val‖ < 1 - s}

structure Prepared (P : Joined (topFoot a)) extends Corner P where
  s : ℝ
  spos : 0 < s
  smaller : s < r
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  outward : angle r ⊆ rounded g r
  change : angle r ≃ₜ rounded g r
  fixed : ∀ p, p.val ∉ square (s/2) → (change p).val = p.val
  graph : ∀ p, (change p).val.1 - (change p).val.2 = p.val.1 - p.val.2 ∧
    ((change p).val.1 + (change p).val.2 = g (p.val.1 - p.val.2) ↔
      p.val.1 + p.val.2 = -|p.val.1 - p.val.2|)
  band : Band (inside k q (s/2)) r → P.Z
  bandOpen : IsOpenEmbedding band
  plusEq : ∀ p : inside k q (s/2) × Half r,
    band (p.1,plus p.2) = P.old (cylinderBand a small p)
  minusEq : ∀ p : inside k q (s/2) × Half r,
    band (p.1,minus p.2) = P.block (diskBand small p)

namespace Prepared
variable {P} (D : Prepared P)

def chart (p : Rim k q × rounded D.g D.r) := D.j (p.1,D.change.symm p.2)

def zone : Set P.Z := D.chart '' {p | (D.change.symm p.2).val ∈ square D.s}

structure Atlas (D : Prepared P) where
  S : Manifold (d+1) .halfSpace P.Z
  boundary_eq : boundary S = range P.bottom ∪ P.outgoing
  patchPlot : ∀ z, matchesAt (seamPlots k q (rounded D.g D.r)) (charts S) D.chart z
  bandPlot : ∀ z, matchesAt (bandPlots (inside k q (D.s/2)) D.r) (charts S) D.band z
  original : ∀ x, P.old x ∉ D.zone → x ∉ range (topFoot a) →
    matchesAt (cyl L) (charts S) P.old x
  added : ∀ p, P.block p ∉ D.zone → p ∉ range wall →
    matchesAt (handlePlots k q) (charts S) P.block p

namespace Atlas
variable {D} (A : Atlas D)

def body : Body.{u} (d+1) := ⟨P.Z,.halfSpace,A.S⟩

end Atlas
end Prepared

def prepareType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    (P : Joined (topFoot a)), Nonempty (Prepared P)

end TraceCharts

def topologicalTraceType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} (a : Framing L k q), Nonempty (Joined (topFoot a))

end JointTopology.Surgery
