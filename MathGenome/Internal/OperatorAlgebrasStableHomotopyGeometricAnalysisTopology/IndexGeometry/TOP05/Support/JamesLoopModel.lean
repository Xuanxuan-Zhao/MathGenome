import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesLoopModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs Topology Set
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesLoopModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev Coord (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev Sph (r : ℕ) := Metric.sphere (0 : Coord (r+1)) 1
abbrev pole (r : ℕ) : Sph r := (Spaces.sphere r).point
abbrev Plane := ℝ × ℝ
def finite (r : ℕ) : Coord r → Sph r :=
  let : Fact (Module.finrank ℝ (Coord (r+1)) = r+1) := ⟨by simp [Coord]⟩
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

def axes : Plane ≃ₜ Coord 2 :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane) (F := Coord 2)
    (by simp [Plane,Coord,Module.finrank_prod])).toHomeomorph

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

abbrev Square := I × I
def j := Prod.map line line
def k : Plane → Sph 2 := finite 2 ∘ axes
lemma jo : IsOpenEmbedding j := line_open.prodMap line_open
lemma ko : IsOpenEmbedding k := (finite_open 2).comp axes.isOpenEmbedding
lemma kr (y : Sph 2) : y ≠ pole 2 ↔ y ∈ range k := by
  rw [finite_range]
  exact (axes.surjective.range_comp (finite 2)).symm ▸ Iff.rfl

def q : Square → Sph 2 := Function.extend j k (fun _ => pole 2)
lemma inside (p : Plane) : q (j p) = k p := jo.injective.extend_apply _ _ _
lemma outside {x : Square} (h : x ∉ range j) : q x = pole 2 := by
  classical
  simp [q,Function.extend,show ¬ ∃ p, j p = x from h]

lemma pre {s : Set (Sph 2)} (hs : pole 2 ∉ s) : q ⁻¹' s = j '' (k ⁻¹' s) := by
  ext x
  constructor
  · intro h
    by_cases hx : x ∈ range j
    · obtain ⟨p,rfl⟩ := hx
      exact ⟨p,by simpa only [mem_preimage,inside] using h,rfl⟩
    exact (hs (outside hx ▸ (show q x ∈ s from h))).elim
  · rintro ⟨p,h,rfl⟩
    simpa only [mem_preimage,inside] using h

lemma qc : Continuous q := by
  rw [continuous_def]
  intro s hs
  by_cases h : pole 2 ∈ s
  · rw [← isClosed_compl_iff,← preimage_compl,pre (notMem_compl_iff.mpr h)]
    exact ((ko.isInducing.isCompact_preimage' hs.isClosed_compl.isCompact
      (fun y hy => (kr y).mp (fun e => hy (e.symm ▸ h)))).image jo.continuous).isClosed
  rw [pre h]
  exact jo.isOpenMap _ (hs.preimage ko.continuous)

lemma edge {s t : I} (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) : q (s,t) = pole 2 := by
  apply outside
  simp only [j, range_prodMap, mem_prod, line_range]
  tauto

lemma qs : Function.Surjective q := by
  intro y
  by_cases h : y = pole 2
  · exact ⟨(0,0), (edge (.inl rfl)).trans h.symm⟩
  obtain ⟨x,rfl⟩ := (kr y).mp h
  exact ⟨j x,inside x⟩

lemma quotient (A : Type) [TopologicalSpace A] :
    IsQuotientMap (Prod.map (id : A → A) q) :=
  let hp := (isProperMap_id (X := A)).prodMap qc.isProperMap
  hp.isClosedMap.isQuotientMap hp.continuous (Function.surjective_id.prodMap qs)

variable {Y : BasedSpace.{0}}
abbrev D (Y : BasedSpace.{0}) := Path (Path.refl Y.point) (Path.refl Y.point)
abbrev M (Y : BasedSpace.{0}) := Spaces.mappingSpace (Spaces.sphere 2) Y

def evaluate (d : D Y) (x : Square) : Y := d x.1 x.2

def descend (d : D Y) : Sph 2 → Y :=
  Function.extend k (evaluate d ∘ j) (fun _ => Y.point)

lemma descend_pole (d : D Y) : descend d (pole 2) = Y.point := by
  have h : ¬ ∃ p, k p = pole 2 := fun e => (kr _).mpr e rfl
  simp [descend, Function.extend,h]

lemma descend_q (d : D Y) (x : Square) : descend d (q x) = evaluate d x := by
  by_cases h : x ∈ range j
  · obtain ⟨p,rfl⟩ := h
    rw [inside]
    exact ko.injective.extend_apply (evaluate d ∘ j) (fun _ => Y.point) p
  rw [outside h, descend_pole]
  rcases x with ⟨s,t⟩
  simp only [j,range_prodMap,mem_prod,line_range] at h
  have he : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 := by tauto
  rcases he with rfl|rfl|rfl|rfl <;> simp [evaluate]

lemma dc (d : D Y) : Continuous (descend d) := by
  apply (qc.isClosedMap.isQuotientMap qc qs).continuous_iff.mpr
  rw [show descend d ∘ q = evaluate d from funext (descend_q d)]
  unfold evaluate
  fun_prop

def forward (d : D Y) : BasedMap (Spaces.sphere 2) Y :=
  ⟨⟨descend d, dc d⟩,descend_pole d⟩

lemma at_edge (f : BasedMap (Spaces.sphere 2) Y) {s t : I}
    (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) : f (q (s,t)) = Y.point :=
  (congrArg f (edge h)).trans f.point_eq

def row (f : BasedMap (Spaces.sphere 2) Y) (s : I) : Path Y.point Y.point where
  toFun t := f (q (s,t))
  continuous_toFun := f.hom.continuous.comp (qc.comp (continuous_const.prodMk continuous_id))
  source' := at_edge f (by tauto)
  target' := at_edge f (by tauto)

def backward (f : BasedMap (Spaces.sphere 2) Y) : D Y where
  toFun := row f
  continuous_toFun := Path.continuous_uncurry_iff.mp (f.hom.continuous.comp qc)
  source' := Path.ext (funext fun _ => at_edge f (.inl rfl))
  target' := Path.ext (funext fun _ => at_edge f (.inr (.inl rfl)))

def forget (f : M Y) : C(Sph 2,Y) := BasedMap.hom (X := Spaces.sphere 2) (Y := Y) f

variable [FirstCountableTopology C(Sph 2,Y)]

/-- Kification preserves the induced topology in the first countable case. -/
lemma inducing : IsInducing (forget (Y := Y)) := by
  let : TopologicalSpace (BasedMap (Spaces.sphere 2) Y) :=
    TopologicalSpace.induced BasedMap.hom (inferInstance : TopologicalSpace C(Sph 2,Y))
  let : FirstCountableTopology (BasedMap (Spaces.sphere 2) Y) :=
    TopologicalSpace.firstCountableTopology_induced (BasedMap (Spaces.sphere 2) Y) C(Sph 2,Y)
      (BasedMap.hom (X := Spaces.sphere 2) (Y := Y))
  exact ⟨(eq_compactlyGenerated.{0} (X := BasedMap (Spaces.sphere 2) Y)).symm⟩

lemma forward_cont : Continuous (show D Y → M Y from forward) := by
  apply inducing.continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (quotient (D Y)).continuous_iff.mpr
  change Continuous (fun z : D Y × Square => descend z.1 (q z.2))
  simp_rw [descend_q]
  exact (continuous_fst.eval continuous_snd.fst).eval continuous_snd.snd

lemma backward_cont : Continuous (show M Y → D Y from backward) := by
  apply Path.continuous_uncurry_iff.mp
  apply Path.continuous_uncurry_iff.mp
  exact (inducing.continuous.comp continuous_fst.fst).eval
    (qc.comp (continuous_fst.snd.prodMk continuous_snd))

def comparison (Y : BasedSpace.{0}) [FirstCountableTopology C(Sph 2,Y)] :
    D Y ≃ₜ M Y where
  toFun := forward
  invFun := backward
  left_inv d := Path.ext (funext fun s => Path.ext (funext fun t => descend_q d (s,t)))
  right_inv f := by
    apply BasedMap.ext
    intro y
    obtain ⟨x,rfl⟩ := qs y
    exact descend_q (backward f) x
  continuous_toFun := forward_cont
  continuous_invFun := backward_cont

open private homeomorph_isWeakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers

theorem result : JamesLoopModelSpec.result := by
  intro r _
  let Y := Spaces.sphere (r+1+1)
  let : FirstCountableTopology C(Sph 2,Y) :=
    inferInstanceAs (FirstCountableTopology C(Sph 2,Sph (r+1+1)))
  refine ⟨_, ?_, homeomorph_isWeakEquivalence (comparison Y)⟩
  apply BasedMap.ext
  intro y
  obtain ⟨x,rfl⟩ := qs y
  exact descend_q (Y := Y) (Path.refl (Path.refl Y.point)) x

end IndexGeometry.TOP05.JamesLoopModel
