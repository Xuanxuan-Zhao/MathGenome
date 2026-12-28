import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelRimChart
noncomputable section
namespace JointTopology.Cancellation.SignedChart
open Set Topology Filter
universe u v

/-- An open gluing, with the intersection parametrized from the model side. -/
structure UnionSpace {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set Y} (f : U → X) where
  Z : Type (max u v)
  [top : TopologicalSpace Z]
  haus : T2Space Z
  count : SecondCountableTopology Z
  old : X → Z
  chart : Y → Z
  oldOpen : IsOpenEmbedding old
  chartOpen : IsOpenEmbedding chart
  meet : ∀ x y, old x = chart y ↔ ∃ a : U, f a = x ∧ a.val = y
  cover : ∀ z, z ∈ range old ∨ z ∈ range chart

attribute [instance] UnionSpace.top UnionSpace.haus UnionSpace.count
open HandleData SurgeryData SmoothManifolds
open CancelData (Point Width Radius P Q Y H firstRegion)
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}

def horizontal (x : Point k q) : V k × V q := (x.1,x.2.2)
/-- Data on the old plane. The required domain only concerns height zero. -/
structure PlaneChart (p : Prepared J N) where
  U : Set (V k × V q)
  opened : IsOpen U
  put : U → L.X
  product : openProduct (ambient Subtype.val) (charts L.smooth) put
  room : ∀ x ∈ LocalField.patch (k := k) (q := q) p.w p.w' p.δ,
    x.2.1 = 0 → horizontal x ∈ U

namespace PlaneChart
variable {p : Prepared J N} (B : PlaneChart p)

structure WidthChoice (B : PlaneChart p) where
  ε : ℝ
  pos : 0 < ε
  low : ∀ x ∈ LocalField.patch (k := k) (q := q) p.w p.w' p.δ,
    x.2.1 ≤ ε → horizontal x ∈ B.U

variable (w : B.WidthChoice)
namespace WidthChoice

def main (w : B.WidthChoice) : Set (Point k q) :=
  {x | -w.ε < x.2.1 ∧ (w.ε < x.2.1 ∨ horizontal x ∈ B.U)}

variable {B}
lemma mainOpen : IsOpen w.main :=
  (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_const continuous_snd.fst).union
      (B.opened.preimage (show Continuous (@horizontal k q) by unfold horizontal; fun_prop)))

lemma patchMain : LocalField.patch p.w p.w' p.δ ⊆ w.main := by
  intro x hx
  exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr w.pos) hx.1,or_iff_not_imp_left.mpr
    (fun hn => w.low x hx (le_of_not_gt hn))⟩

abbrev Strip (w : B.WidthChoice) := L.X × Ioo (-w.ε) w.ε
def overlap (w : B.WidthChoice) : Set w.main := {x | x.val.2.1 < w.ε}

lemma overlapOpen : IsOpen w.overlap :=
  isOpen_lt continuous_subtype_val.snd.fst continuous_const

def pair (x : w.overlap) : B.U × Ioo (-w.ε) w.ε :=
  (⟨horizontal x.val.val,x.val.property.2.resolve_left (not_lt.mpr x.property.le)⟩,
   ⟨x.val.val.2.1,x.val.property.1,x.property⟩)

def transition (x : w.overlap) : w.Strip := (B.put (w.pair x).1,(w.pair x).2)
end WidthChoice
variable {B} {w : B.WidthChoice} (G : UnionSpace w.transition)

namespace Domain
open CollarExit FlowCollar

def height (z : G.Z) : ℝ := by
  classical
  exact if h : z ∈ range G.old then h.choose.2.val
    else ((G.cover z).resolve_left h).choose.val.2.1
def first : Set G.Z :=
  {z | height G z ≤ 0} ∪ G.chart '' {x | x.val ∈ firstRegion p.r p.w}
end Domain
namespace Atlas
open scoped ContDiff
local notation "E" => ModelData.Euclidean
variable {m : ℕ} {s : Set (E m)} {z : s}
  {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

abbrev Good (z : s) (g : s → F) := ambient id s g z
lemma zero_patch : (0 : Point k q) ∈ LocalField.patch p.w p.w' p.δ := by
  refine ⟨le_rfl,.inr ⟨?_,?_⟩⟩
  · simp [Y]
  simp [Q]
  linarith [p.w'.property,sq_nonneg p.δ.val]

instance mainNonempty : Nonempty w.main := ⟨⟨0,w.patchMain zero_patch⟩⟩

instance stripNonempty : Nonempty w.Strip :=
  ⟨B.put ⟨horizontal 0,B.room 0 zero_patch rfl⟩,⟨0,neg_lt_zero.mpr w.pos,w.pos⟩⟩

def modelRead := (G.chartOpen.toOpenPartialHomeomorph G.chart).symm
def oldRead := (G.oldOpen.toOpenPartialHomeomorph G.old).symm
def stripPlots : Plots w.Strip :=
  HandleData.pair (charts L.smooth) (ambient Subtype.val)
def plots : Plots G.Z := fun s f z =>
  ContinuousAt f z ∧
  (f z ∈ (modelRead G).source → Good z (fun y => (modelRead G (f y)).val)) ∧
  (f z ∈ (oldRead G).source → stripPlots s (oldRead G ∘ f) z)
open Domain
section Lower
variable {W : Body.{u} (d+1)} {b : L.X → W.X} (C : Collar L.smooth W b)

abbrev CollarDom := L.X × Ico (0:ℝ) C.width

def scale (w : B.WidthChoice) := -(w.ε / C.width)

lemma scale_neg : scale C w < 0 := neg_lt_zero.mpr (div_pos w.pos C.pos)

lemma scale_width : scale C w * C.width = -w.ε := by
  rw [scale,neg_mul,div_mul_cancel₀ _ C.pos.ne']

def inside (w : B.WidthChoice) (t : Ico (0:ℝ) C.width) : Ioo (-w.ε) w.ε :=
  ⟨scale C w * t.val,by
    rw [← scale_width C]
    exact mul_lt_mul_of_neg_left t.property.2 (scale_neg C),
    (mul_nonpos_of_nonpos_of_nonneg (scale_neg C).le t.property.1).trans_lt w.pos⟩

def inward (x : CollarDom C) := G.old (x.1,inside C w x.2)
end Lower
section Comparison
variable {A : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  {S₀ : Manifold (d+1) .euclidean G.Z} (c : Collared C)

/-- Compare the signed first region with the rounded body via two open
pieces. The overlap can be confined to the deep end of the collar. -/
structure Comparison (G : UnionSpace w.transition) (c : Collared C) where
  put : G.Z → D.W.X
  embedding : IsOpenEmbedding ((first G).domRestrict put)
  test : ∀ {n} (s : Set (E n)) (g : s → first G) (x : s),
    plots G s (Subtype.val ∘ g) x ↔ charts D.W.smooth s (fun y => put (g y).val) x
  face : ∀ z ∈ first G, put z ∈ boundary D.W.smooth ↔ z ∈ frontier (first G)
  V : Set C.W.X
  opened : IsOpen V
  away : ∀ x, C.incoming.map x ∈ V
  old : C.W.X → D.W.X
  inj : InjOn old V
  continuous : ContinuousOn old V
  smooth : ∀ x ∈ V, matchesAt (charts C.W.smooth) (charts D.W.smooth) old x
  fixed : ∀ x, old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old
  oldCover : ∀ x, x ∈ V ∨ x ∈ range c.right.j
  newCover : ∀ y, y ∈ old '' V ∨ y ∈ put '' first G
  overlap : ∀ t, c.right.j t ∈ V → old (c.right.j t) = put (inward G c.right t)
  separate : ∀ x ∈ V, old x ∈ put '' first G → x ∈ range c.right.j
  outer : Disjoint (old '' V) (range D.outgoing.map)

namespace Comparison
variable {G c}
open FramedFilling Radial

/-- It remains to identify only the two pieces of the outgoing boundary.
All heights in the formulas are coordinates of the original model chart. -/
structure Marked (K : Comparison G c) : Prop where
  axis : ∀ x : w.main, ‖x.val.2.2‖ ≤ p.δ.val → Y x.val ≤ 3 → H p.r p.w x.val = 0 →
    -x.val.2.1 - P x.val ≤ p.σ → ∀ y, p.axial x.val y →
      K.put (G.chart x) = D.outgoing.map y
  disk : ∀ b : band p.T p.ρ, p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) →
    ‖(FramedFilling.flat p.T p.ρ b).2‖ ≤ p.δ.val →
    ∀ x : w.main, x.val = ((FramedFilling.flat p.T p.ρ b).1,0,(FramedFilling.flat p.T p.ρ b).2) →
      K.put (G.chart x) = D.outgoing.map (p.N.a b.val)
end Comparison

open FramedFilling

def firstCompareType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (S : Step C.outgoing D.outgoing a)
    (p : Prepared S.endMap N), Collared C →
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ B : PlaneChart p,
    (∀ v : Wall k (q+1), let x := FirstChart.block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) →
    (∀ b : band p.T p.ρ, ∃ y : B.U, y.val = FramedFilling.flat p.T p.ρ b ∧
      ∃ t : complement a, B.put y = t.val ∧ S.endMap.keep t = p.N.a b.val) →
    ∀ (w : B.WidthChoice) (G : UnionSpace w.transition),
      ∃ c : Collared C, ∃ K : Comparison G c, K.Marked

end Comparison
end Atlas
end PlaneChart
end JointTopology.Cancellation.SignedChart
