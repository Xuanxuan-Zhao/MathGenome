import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBlockGeometry

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology Structures HandleOrder
open scoped unitInterval
open Classical

namespace Widen
variable {d : ℕ}
structure Extension (N : Body.{0} d) where
  L : Closed.{0} d
  j : N.X → L.X
  emb : IsEmbedding j
  smooth : ∀ x, matchesAt (charts N.smooth) (charts L.smooth) j x
  inside : IsOpen (j '' (boundary N.smooth)ᶜ)

def extensionSpec : Prop := ∀ {d : ℕ} (N : Body.{0} d), CompactSpace N.X → Nonempty (Extension N)

def enlargeSpec : Prop :=
  ∀ {d k q m : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {S : Set X}
    (T : Trace A S k q m), k+q = d+1 → Nonempty T.Enlargement

def foot_insideSpec : Prop :=
  ∀ {d k q m : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {S : Set X}
    {T : Trace A S k q m} (E : T.Enlargement) (i : Fin m),
    range (T.foot i) ⊆ interior (E.footprint i)

def wider_exteriorSpec : Prop :=
  ∀ {d k q m : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {S : Set X}
    {T : Trace A S k q m} (E : T.Enlargement), k+q = d+1 →
    ∃ F : T.Enlargement, (∀ i, F.footprint i ⊆ interior (E.footprint i)) ∧
      E.outside ⊆ interior F.outside
end Widen

namespace ProductRegion
variable {X : Type} [TopologicalSpace X] (R : ProductRegion X)
def upValue : ↥R.base ≃ₜ ↥R.top :=
  (R.emb.comp (isEmbedding_graph (continuous_const (y := (1 : I))))).toHomeomorph

def reverseValue : ProductRegion X where
  base := R.top
  map z := R.map (R.upValue.symm z.1,unitInterval.symm z.2)
  emb := R.emb.comp (R.upValue.symm.isEmbedding.prodMap unitInterval.symmHomeomorph.isEmbedding)
  zero x := by
    rw [unitInterval.symm_zero]
    exact congrArg Subtype.val (R.upValue.apply_symm_apply x)

def upType := ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X), ↥R.base ≃ₜ ↥R.top
def reverseType := ∀ {X : Type} [TopologicalSpace X], ProductRegion X → ProductRegion X

def symm_plotSpec : Prop :=
  ∀ {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {f : s → I} {x : s},
    ambient Subtype.val s f x → ambient Subtype.val s (unitInterval.symm ∘ f) x

def reverse_atSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    ∀ (x : ↥R.base) (t : I), R.reverseValue.map (R.upValue x,t) = R.map (x,unitInterval.symm t)

def reverse_rangeSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    range R.reverseValue.map = range R.map

def reverse_topSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    R.reverseValue.top = R.base

def reverse_sideSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    ∀ {S : Set X}, (∀ z, R.map z ∈ S ↔ z.1.val ∈ S) →
    ∀ z, R.reverseValue.map z ∈ S ↔ z.1.val ∈ S

def reverse_regularSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : ℕ} (R : ProductRegion X),
    ∀ {A : Atlas X d}, R.regular A → R.reverseValue.regular A

def top_compactSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    IsCompact R.base → IsCompact R.top

def top_subsetSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    R.top ⊆ range R.map

def top_disjointSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (R : ProductRegion X),
    Disjoint R.base R.top

end ProductRegion

def body_testsSpec : Prop :=
  ∀ {d : ℕ} (W : Body.{0} d), @tests W.X _ d (patches W.smooth.smoothStructure.val) =
    @charts d _ _ _ W.smooth

variable {d : ℕ}
namespace Ends
variable {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ} (hr : r ∈ Ioo 0 J.width)

def time (hr : r ∈ Ioo 0 J.width) (t : I) : Ico (0:ℝ) J.width :=
  ⟨r*t.val,mul_nonneg hr.1.le t.property.1,(mul_le_of_le_one_right hr.1.le t.property.2).trans_lt hr.2⟩

theorem time_emb : IsEmbedding (time J hr) := by
  have h : Continuous (time J hr) := by unfold time; fun_prop
  exact (h.isClosedEmbedding fun x y e => Subtype.ext (mul_left_cancel₀ hr.1.ne'
    (show r*x.val = r*y.val from congrArg Subtype.val e))).isEmbedding
include J in
theorem base_emb : IsEmbedding i := by
  rw [show i = J.j ∘ (fun x => (x,⟨0,le_rfl,J.pos⟩)) from (funext J.base).symm]
  exact J.product.1.isEmbedding.comp (isEmbedding_graph continuous_const)

def coord (J : Collar M.smooth W i) : M.X ≃ₜ ↥(range i) := (base_emb J).toHomeomorph

def slabValue (hr : r ∈ Ioo 0 J.width) : ProductRegion W.X where
  base := range i
  map p := J.j ((coord J).symm p.1,time J hr p.2)
  emb := J.product.1.isEmbedding.comp ((coord J).symm.isEmbedding.prodMap (time_emb J hr))
  zero x := by
    have e : time J hr 0 = ⟨0,le_rfl,J.pos⟩ := Subtype.ext (mul_zero _)
    rw [e,J.base]
    exact congrArg Subtype.val ((coord J).apply_symm_apply x)

def slabType :=
  ∀ {d : ℕ} {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ}, r ∈ Ioo 0 J.width → ProductRegion W.X

def regularSpec : Prop :=
  ∀ {d : ℕ} {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ} (hr : r ∈ Ioo 0 J.width),
    (slabValue J hr).regular (patches W.smooth.smoothStructure.val)

def slab_atSpec : Prop :=
  ∀ {d : ℕ} {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ} (hr : r ∈ Ioo 0 J.width),
    ∀ (x : M.X) (t : I), (slabValue J hr).map (coord J x,t) = J.j (x,time J hr t)

def slab_topSpec : Prop :=
  ∀ {d : ℕ} {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ} (hr : r ∈ Ioo 0 J.width),
    (slabValue J hr).top = range (fun x => J.j (x,⟨r,hr.1.le,hr.2⟩))

def slab_rangeSpec : Prop :=
  ∀ {d : ℕ} {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ} (hr : r ∈ Ioo 0 J.width),
    range (slabValue J hr).map = strip J r ∪ (slabValue J hr).top
end Ends

namespace Borders
open Ends
variable {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
  (p : Relative J xs)

def startValue := slabValue J.left p.ha
def finishValue := (slabValue J.right p.hb).reverseValue

def endType := ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C}
  {xs : List (ℕ × ℕ)}, Relative J xs → ProductRegion C.W.X

def start_baseSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (startValue p).base = range C.incoming.map

def start_regularSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (startValue p).regular (patches C.W.smooth.smoothStructure.val)

def finish_regularSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (finishValue p).regular (patches C.W.smooth.smoothStructure.val)

def start_topSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (startValue p).top = range (p.embed ∘ p.middle.incoming.map)

def finish_baseSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (finishValue p).base = range (p.embed ∘ p.middle.outgoing.map)

def finish_topSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (finishValue p).top = range C.outgoing.map

def start_rangeSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), range (startValue p).map = strip J.left p.a ∪ (startValue p).top

def finish_rangeSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), range (finishValue p).map = strip J.right p.b ∪ (finishValue p).base

def meet_startSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), range (startValue p).map ∩ range p.embed = (startValue p).top

def meet_finishSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), (range (startValue p).map ∪ range p.embed) ∩ range (finishValue p).map = (finishValue p).base

def finish_cutSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), range p.embed ∩ range (finishValue p).map = (finishValue p).base

def coverSpec : Prop :=
  ∀ {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs), range (startValue p).map ∪ range p.embed ∪ range (finishValue p).map = univ
end Borders
end IndexGeometry.TOP08.HandleBlockGeometry
