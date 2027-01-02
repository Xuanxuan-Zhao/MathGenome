import Mathlib.Order.Interval.Set.IsoIoo
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers

import Mathlib.Geometry.Manifold.Instances.Sphere

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesApproximation

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs Topology

namespace IndexGeometry.TOP05.JamesApproximation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Whisker

abbrev Coord (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev Sph (r : ℕ) := Metric.sphere (0 : Coord (r+1)) 1
abbrev pole (r : ℕ) : Sph r := (Spaces.sphere r).point

end Whisker
namespace Scan
open Whisker Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {r n : ℕ}

/- Collapse the complement of a family of open charts to the pole.
For closed sets avoiding the pole use the compact set of finite coordinates. -/
section Collapse
variable {A X E Y : Type} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace E] [TopologicalSpace Y] 
  {j : A × E → A × X} {k : E → Y} {b : Y}

lemma closed_family [T2Space X] (hj : Continuous j) (ha : ∀ a e, (j (a,e)).1 = a)
    {K : Set E} (hK : IsCompact K) :
    IsClosed (j '' (univ ×ˢ K)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : (A × X) × K → X := fun p => (j (p.1.1,p.2.val)).2
  have hf : Continuous f :=
    (hj.comp (continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_snd))).snd
  have he : j '' (univ ×ˢ K) = Prod.fst '' {p : (A × X) × K | f p = p.1.2} := by
    ext x
    constructor
    · rintro ⟨⟨a,e⟩,⟨_,he⟩,rfl⟩
      refine ⟨(j (a,e),⟨e,he⟩),?_,rfl⟩
      change (j ((j (a,e)).1,e)).2 = (j (a,e)).2
      rw [ha]
    · rintro ⟨⟨⟨a,x⟩,e⟩,h,rfl⟩
      exact ⟨(a,e.val),⟨trivial,e.property⟩,Prod.ext (ha _ _) h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hf continuous_fst.snd)

def collapse (j : A × E → A × X) (k : E → Y) (b : Y) :=
  Function.extend j (k ∘ Prod.snd) (fun _ => b)

omit [TopologicalSpace Y] in
lemma collapse_in (hj : IsOpenEmbedding j) (p : A × E) :
    collapse j k b (j p) = k p.2 := hj.injective.extend_apply _ _ _

omit [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y] in
lemma collapse_out {x : A × X} (h : x ∉ range j) : collapse j k b x = b := by
  classical
  simp [collapse,Function.extend,show ¬ ∃ p, j p = x from h]

omit [TopologicalSpace Y] in
lemma collapse_pre (hj : IsOpenEmbedding j) {s : Set Y} (hs : b ∉ s) :
    collapse j k b ⁻¹' s = j '' (univ ×ˢ (k ⁻¹' s)) := by
  ext x
  constructor
  · intro h
    by_cases h' : x ∈ range j
    · obtain ⟨p,rfl⟩ := h'
      exact ⟨p,⟨trivial,by simpa only [mem_preimage,collapse_in hj] using h⟩,rfl⟩
    exact (hs ((collapse_out h' : collapse j k b x = b) ▸ (show collapse j k b x ∈ s from h))).elim
  · rintro ⟨p,⟨_,h⟩,rfl⟩
    simpa only [mem_preimage,collapse_in hj] using h

lemma collapse_cont [T2Space X] [CompactSpace Y] (hj : IsOpenEmbedding j) (ha : ∀ a e, (j (a,e)).1 = a)
    (hk : IsOpenEmbedding k) (hr : ∀ y, y ≠ b → y ∈ range k) :
    Continuous (collapse j k b) := by
  rw [continuous_def]
  intro s hs
  by_cases h : b ∈ s
  · rw [← isClosed_compl_iff,← preimage_compl,collapse_pre hj (notMem_compl_iff.mpr h)]
    exact closed_family hj.continuous ha (hk.isInducing.isCompact_preimage'
      hs.isClosed_compl.isCompact (fun y hy => hr y (fun e => hy (e.symm ▸ h))))
  rw [collapse_pre hj h]
  exact hj.isOpenMap _ (isOpen_univ.prod (hs.preimage hk.continuous))

end Collapse

def finite (r : ℕ) : Coord r → Sph r :=
  letI : Fact (Module.finrank ℝ (Coord (r+1)) = r+1) := ⟨by simp [Coord]⟩
  (stereographic' r (E := Coord (r+1)) (pole r)).symm

lemma finite_open (r : ℕ) : IsOpenEmbedding (finite r) := by
  let : Fact (Module.finrank ℝ (Coord (r+1)) = r+1) := ⟨by simp [Coord]⟩
  exact (stereographic' r (E := Coord (r+1)) (pole r)).symm.isOpenEmbedding (by simp)

lemma finite_range (r : ℕ) (x : Sph r) : x ≠ pole r ↔ x ∈ range (finite r) := by
  let : Fact (Module.finrank ℝ (Coord (r+1)) = r+1) := ⟨by simp [Coord]⟩
  let e := stereographic' r (E := Coord (r+1)) (pole r)
  have he : e.source = {pole r}ᶜ := stereographic'_source _
  constructor
  · intro h
    exact ⟨e x,e.left_inv (by rw [he]; exact h)⟩
  · rintro ⟨v,rfl⟩
    have h := e.map_target (show v ∈ e.target by simp [e])
    rw [he] at h
    exact h

lemma compose_chart {E : Type} [TopologicalSpace E] (e : E ≃ₜ Coord r) :
    ∀ y, y ≠ pole r → y ∈ range (finite r ∘ e) := by
  intro y hy
  obtain ⟨x,rfl⟩ := (finite_range r y).mp hy
  exact ⟨e.symm x,congrArg (finite r) (e.apply_symm_apply x)⟩

section Overlay

variable {ι A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] {b : Y}
  {f : ι → A → Y}

def overlay (b : Y) (f : ι → A → Y) (a : A) : Y := by
  classical
  exact if h : ∃ i, f i a ≠ b then f h.choose a else b

omit [TopologicalSpace A] [TopologicalSpace Y] in
lemma overlay_from {a : A} (h : overlay b f a ≠ b) :
    ∃ i, f i a ≠ b ∧ overlay b f a = f i a := by
  unfold overlay at *
  split at h
  next e => exact ⟨e.choose,e.choose_spec,dite_eq_left e⟩
  next => exact (h rfl).elim

omit [TopologicalSpace A] [TopologicalSpace Y] in
lemma overlay_eq (h : ∀ a i j, f i a ≠ b → f j a ≠ b → i = j)
    {a : A} {i : ι} (hi : f i a ≠ b) : overlay b f a = f i a := by
  have he : ∃ j, f j a ≠ b := ⟨i,hi⟩
  rw [overlay,dite_eq_left he,h a _ _ he.choose_spec hi]

lemma overlay_cont [Finite ι] (hf : ∀ i, Continuous (f i))
    (h : ∀ a i j, f i a ≠ b → f j a ≠ b → i = j) :
    Continuous (overlay b f) := by
  have pre (s : Set Y) (hs : b ∉ s) :
      overlay b f ⁻¹' s = ⋃ i, f i ⁻¹' s := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,e⟩ := overlay_from (a := a) (f := f) (b := b)
        (fun e => hs (e ▸ (show overlay b f a ∈ s from ha)))
      exact mem_iUnion.mpr ⟨i,show f i a ∈ s by rw [← e]; exact ha⟩
    · intro ha
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      have hn : f i a ≠ b := fun e => hs (e ▸ (show f i a ∈ s from hi))
      change overlay b f a ∈ s
      rw [overlay_eq h hn]
      exact hi
  rw [continuous_def]
  intro s hs
  by_cases hb : b ∈ s
  · rw [← isClosed_compl_iff,← preimage_compl,pre _ (notMem_compl_iff.mpr hb)]
    exact isClosed_iUnion_of_finite fun i => hs.isClosed_compl.preimage (hf i)
  rw [pre _ hb]
  exact isOpen_iUnion fun i => hs.preimage (hf i)

end Overlay

end Scan
end IndexGeometry.TOP05.JamesApproximation
open CategoryTheory Topology Set
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesApproximation.May
open KTheoryFoundations.Topology
open KTheoryFoundations.QuasifibrationExcisionSpec

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {E B D A : Type} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace A]

def fiberAction {p : C(E,B)} {q : C(D,A)} (f : C(E,D)) (g : C(B,A))
    (h : ∀ x, q (f x) = g (p x)) (y : B) :
    C(StrictFiber p y, StrictFiber q (g y)) :=
  ⟨fun x => ⟨f x.val,(h x.val).trans (congrArg g x.property)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

structure OverHomotopy (p : C(E,B)) (f : C(E,E)) where
  H : f.Homotopy (ContinuousMap.id E)
  vertical : ∀ t x, p (H (t,x)) = p x

/-- Triviality up to fiberwise homotopy over an open stratum. -/
structure Trivialization (p : C(E,B)) (A : Type) [TopologicalSpace A] where
  coord : C(E,A)
  back : C(B × A,E)
  vertical : ∀ z, p (back z) = z.1
  left : OverHomotopy p (back.comp (p.prodMk coord))
  right : OverHomotopy ContinuousMap.fst ((p.prodMk coord).comp back)

structure Retraction (E D : Type) [TopologicalSpace E] [TopologicalSpace D] where
  retract : C(E,D)
  incl : C(D,E)
  deform : (incl.comp retract).Homotopic (ContinuousMap.id E)
  old : (retract.comp incl).Homotopic (ContinuousMap.id D)

structure Collar (p : C(E,B)) (q : C(D,A)) where
  total : Retraction E D
  base : Retraction B A
  covers : ∀ x, q (total.retract x) = base.retract (p x)
  fiber : ∀ y, IsWeakEquivalence (fiberAction total.retract base.retract covers y)

end IndexGeometry.TOP05.JamesApproximation.May

namespace IndexGeometry.TOP05.JamesApproximation.Rectangles
open JointGeometry.Spectra.Specs JamesApproximationSpec
variable {r n : ℕ}

/-- A rectangle is given by its center and two half-lengths. -/
def Fits (u : Tuple r n) (w : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, 0 < (w i).1 ∧ 0 < (w i).2) ∧ ∀ i j, i ≠ j →
    (w i).1 + (w j).1 ≤ dist (u.1.val i).1 (u.1.val j).1 ∨
    (w i).2 + (w j).2 ≤ dist (u.1.val i).2 (u.1.val j).2

abbrev Ordered (r n : ℕ) := {p : Tuple r n × (Fin n → ℝ × ℝ) // Fits p.1 p.2}
abbrev Raw (r : ℕ) := Σ n, Ordered r n

def graph (v : Raw r) : Set (((ℝ × ℝ) × Spaces.sphere r) × (ℝ × ℝ)) :=
  {x | ∃ i, v.2.val.1.2 i ≠ (Spaces.sphere r).point ∧
    ((v.2.val.1.1.val i,v.2.val.1.2 i),v.2.val.2 i) = x}

abbrev Space (r : ℕ) := Quotient (Setoid.ker (graph (r := r)))
def pack (v : Raw r) : Space r := Quotient.mk _ v
lemma pack_quot : IsQuotientMap (pack (r := r)) := isQuotientMap_quotient_mk'

end IndexGeometry.TOP05.JamesApproximation.Rectangles

namespace IndexGeometry.TOP05.JamesApproximation.May

/-- Horizontal extents in normalized coordinates, with a relation on
positions expressing disjointness of the transverse projections. -/
structure Layout (Z : Type) [TopologicalSpace Z] where
  lo : C(Z,I)
  hi : C(Z,I)
  width : ∀ z, lo z < hi z
  apart : Z → Z → Prop

namespace Layout
variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
  (L : Layout Z) (o : X) {n : ℕ}

abbrev Particle (Z X : Type) := Z × X × I

def live (u : Particle Z X) : Prop := u.2.1 ≠ o ∧ u.2.2 ≠ 0

/-- Only a full-height particle may have another particle to its right
in the same transverse slice. -/
def allowed (u v : Particle Z X) : Prop :=
  L.apart u.1 v.1 ∨ (L.hi u.1 ≤ L.lo v.1 ∧ u.2.2 = 1) ∨
    (L.hi v.1 ≤ L.lo u.1 ∧ v.2.2 = 1)

def valid (u : Fin n → Particle Z X) : Prop :=
  ∀ i j, i ≠ j → live o (u i) → live o (u j) → L.allowed (u i) (u j)

abbrev Ordered (n : ℕ) := {u : Fin n → Particle Z X // L.valid o u}
abbrev Raw := Σ n, L.Ordered o n

def graph (u : L.Raw o) : Set (Particle Z X) := {x | live o x ∧ x ∈ range u.2.val}
abbrev Total := Quotient (Setoid.ker (L.graph o))
def pack (u : L.Raw o) : L.Total o := Quotient.mk _ u
lemma pack_quot : IsQuotientMap (L.pack o) := isQuotientMap_quotient_mk'

def nil : L.Raw o := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩

omit [TopologicalSpace X] in
lemma graph_nil : L.graph o (L.nil o) = ∅ := by
  ext x
  exact ⟨fun ⟨_,i,_⟩ => Fin.elim0 i,fun h => h.elim⟩

end Layout
end IndexGeometry.TOP05.JamesApproximation.May

namespace IndexGeometry.TOP05.JamesApproximation.May
open Whisker Scan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def half : Ioo (-1 : ℝ) 1 ≃o Ioo (0 : I) 1 where
  toFun x := by
    obtain ⟨a,b⟩ := x.property
    have h : 0 < (x.val + 1)/2 := by linarith
    have k : (x.val + 1)/2 < 1 := by linarith
    exact ⟨⟨_,h.le,k.le⟩,h,k⟩
  invFun y := by
    have a : 0 < y.val.val := y.property.1
    have b : y.val.val < 1 := y.property.2
    exact ⟨2*y.val.val - 1,by constructor <;> linarith⟩
  left_inv x := by apply Subtype.ext; change 2*((x.val+1)/2)-1 = x.val; ring
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change (2*y.val.val-1+1)/2 = y.val.val
    ring
  map_rel_iff' := by
    intro x y
    change (x.val + 1)/2 ≤ (y.val + 1)/2 ↔ x.val ≤ y.val
    constructor <;> intro h <;> linarith

def interiorLine := (orderIsoIooNegOneOne ℝ).trans half
def line (x : ℝ) := (interiorLine x).val

lemma line_open : IsOpenEmbedding line :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.comp interiorLine.toHomeomorph.isOpenEmbedding

lemma line_range (t : I) : t ∈ range line ↔ t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(interiorLine x).property.1.ne',(interiorLine x).property.2.ne⟩
  · rintro ⟨a,b⟩
    let y : Ioo (0:I) 1 := ⟨t,lt_of_le_of_ne t.property.1 a.symm,lt_of_le_of_ne t.property.2 b⟩
    exact ⟨interiorLine.symm y, congrArg Subtype.val (interiorLine.apply_symm_apply y)⟩

variable {r : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
def splitCoord (r : ℕ) : Coord r × ℝ ≃ₜ Coord (r+1) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Coord r × ℝ) (F := Coord (r+1))
    (by simp [Coord,Module.finrank_prod])).toHomeomorph

def patch (r : ℕ) := Prod.map (finite r) line
lemma patch_open (r : ℕ) : IsOpenEmbedding (patch r) := (finite_open r).prodMap line_open

def raiseLabel (r : ℕ) (p : Sph r × I) : Sph (r+1) :=
  collapse (Prod.map (@id Unit) (patch r)) (finite (r+1) ∘ splitCoord r) (pole (r+1)) ((),p)

lemma raise_cont (r : ℕ) : Continuous (raiseLabel r) := by
  have h := collapse_cont (j := Prod.map (@id Unit) (patch r))
    (k := finite (r+1) ∘ splitCoord r) (b := pole (r+1))
    (IsOpenEmbedding.id.prodMap (patch_open r)) (fun _ _ => rfl)
    ((finite_open (r+1)).comp (splitCoord r).isOpenEmbedding) (compose_chart (splitCoord r))
  exact h.comp (continuous_const.prodMk continuous_id)

lemma raise_patch (v : Coord r × ℝ) :
    raiseLabel r (patch r v) = finite (r+1) (splitCoord r v) :=
  collapse_in (j := Prod.map (@id Unit) (patch r))
    (k := finite (r+1) ∘ splitCoord r) (b := pole (r+1))
    (IsOpenEmbedding.id.prodMap (patch_open r)) ((),v)

lemma raised (p : Sph r × I) :
    raiseLabel r p ≠ pole (r+1) ↔ p.1 ≠ pole r ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  constructor
  · intro h
    have hm : ((),p) ∈ range (Prod.map (@id Unit) (patch r)) := by
      by_contra hn
      exact h (collapse_out hn)
    obtain ⟨⟨_,x,t⟩,e⟩ := hm
    have he : patch r (x,t) = p := congrArg Prod.snd e
    subst p
    exact ⟨(finite_range _ _).mpr ⟨x,rfl⟩,(line_range _).mp ⟨t,rfl⟩⟩
  · rintro ⟨h,k⟩
    obtain ⟨x,hx⟩ := (finite_range _ _).mp h
    obtain ⟨t,ht⟩ := (line_range _).mpr k
    have he : patch r (x,t) = p := Prod.ext hx ht
    rw [← he,raise_patch]
    exact (finite_range _ _).mpr ⟨_,rfl⟩

def active (r : ℕ) := {p : Sph r × I | p.1 ≠ pole r ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}

lemma patch_range (r : ℕ) : range (patch r) = active r := by
  ext p
  constructor
  · rintro ⟨⟨x,t⟩,rfl⟩
    exact (raised _).mp (by rw [raise_patch]; exact (finite_range _ _).mpr ⟨_,rfl⟩)
  · rintro ⟨h,k⟩
    obtain ⟨x,hx⟩ := (finite_range _ _).mp h
    obtain ⟨t,ht⟩ := (line_range _).mpr k
    exact ⟨(x,t),Prod.ext hx ht⟩

def raiseHomeo (r : ℕ) : active r ≃ₜ ({pole (r+1)}ᶜ : Set (Sph (r+1))) :=
  (Homeomorph.setCongr (patch_range r).symm).trans
    ((patch_open r).toIsEmbedding.toHomeomorph.symm.trans
      ((splitCoord r).trans ((finite_open (r+1)).toIsEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (Set.ext fun x => (finite_range _ x).symm)))))

lemma raiseHomeo_apply (x : active r) : (raiseHomeo r x).val = raiseLabel r x.val := by
  obtain ⟨v,e⟩ := (show x.val ∈ range (patch r) by rw [patch_range]; exact x.property)
  have h : (Homeomorph.setCongr (patch_range r).symm x) =
      (patch_open r).toIsEmbedding.toHomeomorph v := Subtype.ext e.symm
  unfold raiseHomeo
  simp only [Homeomorph.trans_apply,h,Homeomorph.symm_apply_apply]
  rw [← e,raise_patch]
  rfl

abbrev Span := ℝ × Ioi (0 : ℝ)
def low (u : Span) := u.1 - u.2.val
def high (u : Span) := u.1 + u.2.val
lemma line_mono : StrictMono line := fun _ _ h => interiorLine.strictMono h

def horizontal : Layout Span where
  lo := ⟨line ∘ low,line_open.continuous.comp (by unfold low; fun_prop)⟩
  hi := ⟨line ∘ high,line_open.continuous.comp (by unfold high; fun_prop)⟩
  width u := line_mono (show u.1 - u.2.val < u.1 + u.2.val by linarith [show 0 < u.2.val from u.2.property])
  apart _ _ := False

def plane : Layout (Span × Span) where
  lo := horizontal.lo.comp ContinuousMap.fst
  hi := horizontal.hi.comp ContinuousMap.fst
  width u := horizontal.width u.1
  apart u v := horizontal.hi u.2 ≤ horizontal.lo v.2 ∨ horizontal.hi v.2 ≤ horizontal.lo u.2

open Layout KTheoryFoundations.QuasifibrationExcisionSpec

abbrev TotalOne (r : ℕ) := horizontal.Total (pole r)
abbrev TotalTwo (r : ℕ) := plane.Total (pole r)
abbrev One (r n : ℕ) := horizontal.Ordered (pole r) n
abbrev Two (r n : ℕ) := plane.Ordered (pole r) n
variable {n : ℕ}

def mark (i : Fin n) (u : One r n) := raiseLabel r (u.val i).2

lemma mark_unique (u : One r n) (i j : Fin n)
    (a : mark i u ≠ pole (r+1)) (b : mark j u ≠ pole (r+1)) : i = j := by
  obtain ⟨hi,h0,h1⟩ := (raised _).mp a
  obtain ⟨hj,k0,k1⟩ := (raised _).mp b
  by_contra h
  rcases u.property i j h ⟨hi,h0⟩ ⟨hj,k0⟩ with e|e|e
  · exact e
  · exact h1 e.2
  · exact k1 e.2

def readOne (u : horizontal.Raw (pole r)) := overlay (pole (r+1)) mark u.2

lemma readOne_hit (u : horizontal.Raw (pole r)) {y : Sph (r+1)} (hy : y ≠ pole (r+1)) :
    readOne u = y ↔ ∃ x ∈ horizontal.graph (pole r) u, raiseLabel r x.2 = y := by
  constructor
  · intro e
    obtain ⟨i,h,eq⟩ := overlay_from (b := pole (r+1)) (a := u.2) (f := mark)
      (fun k => hy (e.symm.trans k))
    obtain ⟨hi,h0,_⟩ := (raised _).mp h
    exact ⟨u.2.val i,⟨⟨hi,h0⟩,i,rfl⟩,eq.symm.trans e⟩
  · rintro ⟨_,⟨_,i,rfl⟩,e⟩
    exact (overlay_eq mark_unique (i := i) (a := u.2) (fun h => hy (e.symm.trans h))).trans e

def first (r : ℕ) : C(TotalOne r,Sph (r+1)) where
  toFun := Quotient.lift readOne (by
    intro u v h
    have he := show horizontal.graph _ u = horizontal.graph _ v from h
    have eq (y) (hy : y ≠ pole (r+1)) : readOne u = y ↔ readOne v = y := by
      rw [readOne_hit _ hy,readOne_hit _ hy,he]
    by_cases hu : readOne u = pole (r+1)
    · by_cases hv : readOne v = pole (r+1)
      · exact hu.trans hv.symm
      exact (eq _ hv).mpr rfl
    exact ((eq _ hu).mp rfl).symm)
  continuous_toFun := by
    apply (horizontal.pack_quot (pole r)).continuous_iff.mpr
    apply continuous_sigma_iff.mpr
    intro m
    apply overlay_cont (f := @mark r m) _ mark_unique
    exact fun i => (raise_cont r).comp ((continuous_apply i).comp continuous_subtype_val).snd

def full {Z : Type} [TopologicalSpace Z] (L : Layout Z) (o : Sph r) (u : L.Raw o) :=
  ∀ x ∈ L.graph o u, x.2.2 = 1

lemma first_zero (u : horizontal.Raw (pole r)) :
    first r (horizontal.pack _ u) = pole (r+1) ↔ full horizontal (pole r) u := by
  change readOne u = _ ↔ _
  constructor
  · intro h x hx
    by_contra hn
    have hy := (raised x.2).mpr ⟨hx.1.1,hx.1.2,hn⟩
    exact hy (((readOne_hit u hy).mpr ⟨x,hx,rfl⟩).symm.trans h)
  · intro h
    by_contra hn
    obtain ⟨x,hx,e⟩ := (readOne_hit u hn).mp rfl
    exact ((raised x.2).mp (fun k => hn (e.symm.trans k))).2.2 (h x hx)

abbrev Intervals (r : ℕ) := StrictFiber (first r) (pole (r+1))
def origin (r : ℕ) : Intervals r :=
  ⟨horizontal.pack _ (horizontal.nil (pole r)),(first_zero _).mpr fun x hx =>
    ((show x ∈ (∅ : Set _) from (horizontal.graph_nil _ ▸ hx))).elim⟩

def drop (x : Particle (Span × Span) (Sph r)) : Particle Span (Sph (r+1)) :=
  (x.1.2,raiseLabel r x.2,1)

lemma drop_live (x : Particle (Span × Span) (Sph r)) :
    live (pole (r+1)) (drop x) ↔ live (pole r) x ∧ x.2.2 ≠ 1 := by
  change (raiseLabel r x.2 ≠ pole (r+1) ∧ (1:I) ≠ 0) ↔ _
  rw [raised]
  exact ⟨fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2⟩,fun h => ⟨⟨h.1.1,h.1.2,h.2⟩,one_ne_zero⟩⟩

def projectOne (u : Two r n) : One (r+1) n :=
  ⟨drop ∘ u.val,by
    intro i j h hi hj
    obtain ⟨ai,bi⟩ := (drop_live _).mp hi
    obtain ⟨aj,bj⟩ := (drop_live _).mp hj
    rcases u.property i j h ai aj with (e|e)|e|e
    · exact Or.inr (Or.inl ⟨e,rfl⟩)
    · exact Or.inr (Or.inr ⟨e,rfl⟩)
    · exact (bi e.2).elim
    · exact (bj e.2).elim⟩

def lower (u : plane.Raw (pole r)) : horizontal.Raw (pole (r+1)) :=
  ⟨u.1,projectOne u.2⟩

lemma lower_graph (u : plane.Raw (pole r)) :
    horizontal.graph _ (lower u) =
      drop '' {x ∈ plane.graph _ u | x.2.2 ≠ 1} := by
  ext y
  constructor
  · rintro ⟨h,i,rfl⟩
    obtain ⟨a,b⟩ := (drop_live _).mp h
    exact ⟨_,⟨⟨a,i,rfl⟩,b⟩,rfl⟩
  · rintro ⟨_,⟨⟨h,i,rfl⟩,b⟩,rfl⟩
    exact ⟨(drop_live _).mpr ⟨h,b⟩,i,rfl⟩

def lowerMap (u : plane.Raw (pole r)) : Intervals (r+1) :=
  ⟨horizontal.pack _ (lower u),(first_zero _).mpr (by rintro _ ⟨_,i,rfl⟩; rfl)⟩

def second (r : ℕ) : C(TotalTwo r,Intervals (r+1)) where
  toFun := Quotient.lift lowerMap (by
    intro u v e
    apply Subtype.ext
    apply Quotient.sound
    change horizontal.graph _ (lower u) = horizontal.graph _ (lower v)
    rw [lower_graph,lower_graph,show plane.graph _ u = plane.graph _ v from e])
  continuous_toFun := by
    apply (plane.pack_quot (pole r)).continuous_iff.mpr
    apply Continuous.subtype_mk (f := horizontal.pack _ ∘ lower)
    apply (horizontal.pack_quot _).continuous.comp
    apply continuous_sigma_iff.mpr
    intro m
    apply continuous_sigmaMk.comp (f := projectOne)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h : Continuous fun u : Two r m => u.val i :=
      (continuous_apply i).comp continuous_subtype_val
    exact h.fst.snd.prodMk (((raise_cont r).comp h.snd).prodMk continuous_const)

lemma second_zero (u : plane.Raw (pole r)) :
    second r (plane.pack _ u) = origin (r+1) ↔ full plane (pole r) u := by
  rw [← Subtype.val_inj]
  change horizontal.pack _ (lower u) = horizontal.pack _ (horizontal.nil _) ↔ _
  have h : horizontal.pack _ (lower u) = horizontal.pack _ (horizontal.nil _) ↔
      horizontal.graph _ (lower u) = horizontal.graph _ (horizontal.nil _) :=
    ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩
  rw [h,lower_graph,horizontal.graph_nil,image_eq_empty]
  exact ⟨fun e x hx => by
    by_contra hn
    have : x ∈ {x ∈ plane.graph _ u | x.2.2 ≠ 1} := ⟨hx,hn⟩
    rw [e] at this
    exact this.elim, fun e => eq_empty_of_forall_notMem fun x hx => hx.2 (e _ hx.1)⟩

namespace Fiber
open Rectangles
abbrev Bead (r : ℕ) := Particle (Span × Span) (Sph r)
def centre (x : Bead r) := (x.1.1.1,x.1.2.1)
def size (x : Bead r) := (x.1.1.2.val,x.1.2.2.val)
def record (x : Bead r) := ((centre x,x.2.1),size x)

def separated (x y : Bead r) :=
  (size x).1 + (size y).1 ≤ dist (centre x).1 (centre y).1 ∨
  (size x).2 + (size y).2 ≤ dist (centre x).2 (centre y).2

lemma sep_span (a b : Span) :
    a.2.val + b.2.val ≤ dist a.1 b.1 ↔
      horizontal.hi a ≤ horizontal.lo b ∨ horizontal.hi b ≤ horizontal.lo a := by
  change _ ↔ line (high a) ≤ line (low b) ∨ line (high b) ≤ line (low a)
  rw [line_mono.le_iff_le,line_mono.le_iff_le,Real.dist_eq,le_abs]
  unfold high low
  constructor
  · rintro (h|h)
    · right; linarith
    · left; linarith
  · rintro (h|h)
    · right; linarith
    · left; linarith

lemma sep_iff (x y : Bead r) (hx : x.2.2 = 1) (hy : y.2.2 = 1) :
    separated x y ↔ plane.allowed x y := by
  unfold separated size centre
  simp only [sep_span,allowed,hx,hy,and_true]
  exact or_comm

lemma distinct {x y : Bead r} (h : separated x y) : centre x ≠ centre y := by
  intro e
  unfold separated at h
  rw [e,dist_self,dist_self] at h
  exact h.elim (fun a => (add_pos (show 0 < (size x).1 from x.1.1.2.property)
    (show 0 < (size y).1 from y.1.1.2.property)).not_ge a)
    (fun a => (add_pos (show 0 < (size x).2 from x.1.2.2.property)
    (show 0 < (size y).2 from y.1.2.2.property)).not_ge a)

def bead (v : Rectangles.Ordered r n) (i : Fin n) : Bead r :=
  ((((v.val.1.1.val i).1,⟨(v.val.2 i).1,(v.property.1 i).1⟩),
    ((v.val.1.1.val i).2,⟨(v.val.2 i).2,(v.property.1 i).2⟩)),v.val.1.2 i,1)

def allUp (v : Rectangles.Ordered r n) : Two r n :=
  ⟨bead v,fun i j h _ _ => (sep_iff _ _ rfl rfl).mp (v.property.2 i j h)⟩

def insert (v : Rectangles.Raw r) : plane.Raw (pole r) := ⟨v.1,allUp v.2⟩

lemma insert_full (v : Rectangles.Raw r) : full plane _ (insert v) := by
  rintro _ ⟨_,i,rfl⟩
  rfl

lemma insert_graph (v : Rectangles.Raw r) :
    record '' plane.graph _ (insert v) = Rectangles.graph v := by
  ext z
  constructor
  · rintro ⟨_,⟨h,i,rfl⟩,rfl⟩
    exact ⟨i,h.1,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨bead v.2 i,⟨⟨h,one_ne_zero⟩,i,rfl⟩,rfl⟩

lemma record_eq {x y : Bead r} (h : record x = record y) (e : x.2.2 = y.2.2) : x = y := by
  simp only [record,centre,size,Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Prod.ext h.1.1.1 (Subtype.ext h.2.1))
    (Prod.ext h.1.1.2 (Subtype.ext h.2.2))) (Prod.ext h.1.2 e)

lemma eq_of_full {u v : plane.Raw (pole r)} (hu : full plane _ u) (hv : full plane _ v)
    (h : record '' plane.graph _ u = record '' plane.graph _ v) :
    plane.pack _ u = plane.pack _ v := by
  apply Quotient.sound
  change plane.graph _ u = plane.graph _ v
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := (show
      record x ∈ record '' plane.graph _ v by rw [← h]; exact mem_image_of_mem record hx)
    exact record_eq e ((hv _ hy).trans (hu _ hx).symm) ▸ hy
  · intro hx
    obtain ⟨y,hy,e⟩ := (show
      record x ∈ record '' plane.graph _ u by rw [h]; exact mem_image_of_mem record hx)
    exact record_eq e ((hu _ hy).trans (hv _ hx).symm) ▸ hy

end Fiber


def firstStage (r n : ℕ) : Set (Sph (r+1)) :=
  if n = 0 then {pole (r+1)} else univ

def survivors (r : ℕ) : TotalOne r → Set (Particle Span (Sph r)) :=
  Quotient.lift (horizontal.graph (pole r)) (fun _ _ h => h)

def secondStage (r n : ℕ) : Set (Intervals (r+1)) :=
  {x | (survivors (r+1) x.val).ncard ≤ n}

def emptyRect (r : ℕ) : Rectangles.Raw r :=
  ⟨0, (JamesApproximationSpec.empty r |>.2, Fin.elim0), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

namespace GeometrySpec
def projections : Prop :=
  ∀ r : ℕ, (∀ u : horizontal.Raw (pole r),
    first r (horizontal.pack _ u) = pole (r+1) ↔ full horizontal (pole r) u) ∧
    (∀ u : plane.Raw (pole r), second r (plane.pack _ u) = origin (r+1) ↔ full plane (pole r) u) ∧
    (∀ x : active r, (raiseHomeo r x).val = raiseLabel r x.val)

def identification : Prop :=
  ∀ r : ℕ, ∃ j : Rectangles.Space r ≃ₜ StrictFiber (second r) (origin (r+1)),
    (∀ v, (j (Rectangles.pack v)).val = plane.pack _ (Fiber.insert v)) ∧
    (j (Rectangles.pack (emptyRect r))).val = plane.pack _ (plane.nil (pole r))

def filteredBase {B : Type} [TopologicalSpace B] (b : B) (F : ℕ → Set B) : Prop :=
  Monotone F ∧ (∀ n, IsClosed (F n)) ∧ F 0 = {b} ∧ ∀ K, IsCompact K → ∃ n, K ⊆ F n

def stages : Prop :=
  ∀ r : ℕ, filteredBase (pole (r+1)) (firstStage r) ∧ filteredBase (origin (r+1)) (secondStage r)

end GeometrySpec
end IndexGeometry.TOP05.JamesApproximation.May
