import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseDomination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collapse

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs Set Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.CollapseDomination
open ConvolutionSpec OrthogonalSpec LevelSpec LevelModel StableModel CollapseDominationSpec

def Liftable (L : BasedSpace.{0}) : Prop :=
  ∀ {A B : BasedSpace.{0}} (p : BasedMap A B), (∀ n, lifts (bd n) p.hom) →
    ∀ b : BasedMap L B, ∃ a : BasedMap L A, p.comp a = b

theorem dominate {K L : Spaces.Objects.{0}} (hl : Liftable L.val)
    (i : BasedMap K.val L.val) (r : BasedMap L.val K.val)
    (h : (r.comp i).hom.HomotopicRel (BasedMap.id K.val).hom {K.val.point}) :
    dominated K := by
  refine ⟨L,Enriched.freeSpec L 0,?_,i,r,h⟩
  intro O hO f X Y p hp
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨g,hg⟩ := hl (orth.map p 0) (diskTest orthConcrete hp 0)
    ((Enriched.freeEquiv (K := L) (a := 0) (X := Y)) b)
  let e := Enriched.freeEquiv (K := L) (a := 0) (X := X)
  refine ⟨⟨e.symm g,hO.hom_ext _ _,?_⟩⟩
  apply (Enriched.freeEquiv (K := L) (a := 0) (X := Y)).injective
  change (orth.map p 0).comp (e (e.symm g)) = _
  exact (congrArg (BasedMap.comp (orth.map p 0)) (e.apply_symm_apply g)).trans hg


section Faces
variable {J : Type} [Fintype J]

/-- The endpoint constraints cutting out the smallest cube face containing x. -/
def marks (x : J → I) : Set (J × Bool) :=
  {p | x p.1 = if p.2 then 1 else 0}

def Cubical (C : Set (J → I)) : Prop :=
  ∀ x ∈ C, ∀ y, marks x ⊆ marks y → y ∈ C

lemma keep {x y : J → I} (h : marks x ⊆ marks y) (j : J) (hj : x j = 0 ∨ x j = 1) :
    y j = x j := by
  rcases hj with e|e
  · rw [e]; exact h (a := (j,false)) e
  · rw [e]; exact h (a := (j,true)) e

lemma marks_mono {x y : J → I} (h : ∀ j, x j = 0 ∨ x j = 1 → y j = x j) :
    marks x ⊆ marks y := by
  rintro ⟨j,b⟩ e
  change y j = _
  cases b
  · exact (h j (.inl e)).trans e
  · exact (h j (.inr e)).trans e

lemma closedFace (x : J → I) : IsClosed {y | marks x ⊆ marks y} := by
  have e : {y | marks x ⊆ marks y} =
      ⋂ j, ⋂ (_ : x j = 0 ∨ x j = 1), {y : J → I | y j = x j} := by
    ext y
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨keep,marks_mono⟩
  rw [e]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply j) continuous_const

lemma Cubical.closed {C : Set (J → I)} (hc : Cubical C) : IsClosed C := by
  have e : C = ⋃ m ∈ marks '' C, {y | m ⊆ marks y} := by
    ext y
    simp only [mem_iUnion,mem_image,mem_ofPred_eq]
    exact ⟨fun h => ⟨_,⟨y,h,rfl⟩,Subset.rfl⟩,
      by rintro ⟨_,⟨x,hx,rfl⟩,h⟩; exact hc x hx y h⟩
  rw [e]
  apply Set.Finite.isClosed_biUnion (Set.toFinite _)
  rintro _ ⟨x,_,rfl⟩
  exact closedFace x

lemma param {C : Set (J → I)} (hc : Cubical C) (x : C) :
    ∃ (n : ℕ) (f : C(Disk n,C)) (g : C(C,Disk n)),
      (∀ z, marks x.val ⊆ marks (f z).val) ∧
      (∀ y : C, marks x.val ⊆ marks y.val → f (g y) = y) ∧
      (∀ z : Disk n, z ∈ Cube.boundary (Fin n) ↔
        ¬ marks (f z).val ⊆ marks x.val) := by
  classical
  let F := {j : J // ¬ (x.val j = 0 ∨ x.val j = 1)}
  let n := Fintype.card F
  let e : F ≃ Fin n := Fintype.equivFin _
  let u (z : Disk n) (j : J) := if h : ¬ (x.val j = 0 ∨ x.val j = 1)
    then z (e ⟨j,h⟩) else x.val j
  have hu (z) : marks x.val ⊆ marks (u z) :=
    marks_mono fun j hj => dite_eq_right (not_not.mpr hj)
  let f : C(Disk n,C) := ⟨fun z => ⟨u z,hc _ x.property _ (hu z)⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    unfold u
    split <;> first | exact continuous_apply _ | exact continuous_const⟩
  let g : C(C,Disk n) := ⟨fun y i => y.val (e.symm i).val,
    continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val⟩
  refine ⟨n,f,g,hu,?_,?_⟩
  · intro y hy
    apply Subtype.ext
    funext j
    change u (g y) j = _
    unfold u
    split
    · rename_i h
      change y.val (e.symm (e ⟨j,h⟩)).val = _
      rw [e.symm_apply_apply]
    · rename_i h
      exact (keep hy j (not_not.mp h)).symm
  · intro z
    constructor
    · rintro ⟨i,hi⟩ sub
      obtain ⟨j,rfl⟩ := e.surjective i
      have he : (f z).val j.val = z (e j) := dite_eq_left j.property
      rw [← he] at hi
      exact j.property ((keep sub _ hi).symm ▸ hi)
    · contrapose!
      intro hz
      apply marks_mono
      intro j hj
      by_cases h : ¬ (x.val j = 0 ∨ x.val j = 1)
      · exact (hz ⟨e ⟨j,h⟩,by rwa [← show (f z).val j = z (e ⟨j,h⟩) from dite_eq_left h]⟩).elim
      exact (keep (hu z) _ (not_not.mp h)).symm

/-- Extend a lift on a maximal subcomplex across a missing face of least dimension. The set of endpoint patterns is finite. -/
theorem Cubical.liftable {C : Set (J → I)} (hc : Cubical C)
    (o : C) (ho : ∀ j, o.val j = 0 ∨ o.val j = 1) : Liftable (based C o) := by
  classical
  intro A B p hp b
  let m (x : C) := marks x.val
  let good := {D : Set C | IsClosed D ∧ o ∈ D ∧
    (∀ x ∈ D, ∀ y, m x ⊆ m y → y ∈ D) ∧
    ∃ a : C → A, ContinuousOn a D ∧ a o = A.point ∧ ∀ y ∈ D, p (a y) = b y}
  have start : {o} ∈ good := by
    refine ⟨isClosed_singleton,rfl,?_,fun _ => A.point,continuousOn_const,rfl,?_⟩
    · rintro x (rfl : x = o) y h
      exact Subtype.ext (funext fun j => keep h j (ho j))
    · rintro y (rfl : y = o)
      exact p.point_eq.trans b.point_eq.symm
  obtain ⟨D,⟨cl,od,down,a,ca,ao,pa⟩,maxD⟩ :=
    Set.Finite.exists_maximalFor' (fun D => m '' D) good (Set.toFinite _) ⟨_,start⟩
  suffices D = univ by
    subst D
    exact ⟨⟨⟨a,continuousOn_univ.mp ca⟩,ao⟩,BasedMap.ext fun y => pa y trivial⟩
  by_contra ne
  obtain ⟨x,hx,maxx⟩ := Set.Finite.exists_maximalFor' m Dᶜ (Set.toFinite _)
    (Set.nonempty_compl.mpr ne)
  obtain ⟨n,f,g,sub,fg,bdry⟩ := param hc x
  have hf (z : Disk n) : f z ∈ D ↔ z ∈ Cube.boundary (Fin n) := by
    rw [bdry]
    exact ⟨fun h k => hx (down _ h _ k),fun k => by
      by_contra h; exact k (maxx h (sub z))⟩
  let u : C(↥(Cube.boundary (Fin n)),A) :=
    ⟨_,ca.comp_continuous (f.continuous.comp continuous_subtype_val)
      (fun z => (hf _).mpr z.property)⟩
  obtain ⟨l,hl,pl⟩ := hp n u (b.hom.comp f)
    (ContinuousMap.ext fun z => pa _ ((hf _).mpr z.property))
  let E := {y | m x ⊆ m y}
  have ce : IsClosed E := (closedFace x.val).preimage continuous_subtype_val
  let a' := D.piecewise a (fun y => l (g y))
  have old : EqOn a' a D := fun _ h => piecewise_eq_of_mem _ _ _ h
  have new : EqOn a' (fun y => l (g y)) E := by
    intro y hy
    by_cases h : y ∈ D
    · rw [old h]
      have hz := (hf (g y)).mp ((fg y hy).symm ▸ h)
      have eq : l (g y) = a (f (g y)) := DFunLike.congr_fun hl ⟨g y,hz⟩
      rwa [fg y hy,eq_comm] at eq
    · exact piecewise_eq_of_notMem _ _ _ h
  have ext : D ∪ E ∈ good := by
    refine ⟨cl.union ce,.inl od,?_,a',?_,(old od).trans ao,?_⟩
    · rintro y (h|h) z k
      · exact .inl (down y h z k)
      · exact .inr (Subset.trans h k)
    · exact (ca.congr old).union_of_isClosed
        ((l.continuous.comp g.continuous).continuousOn.congr new) cl ce
    · rintro y (h|h)
      · rw [old h]; exact pa y h
      · rw [new h]
        have eq : p (l (g y)) = b (f (g y)) := DFunLike.congr_fun pl (g y)
        rwa [fg y h] at eq
  obtain ⟨y,hy,he⟩ := maxD ext (image_mono subset_union_left)
    (mem_image_of_mem m (show x ∈ D ∪ E from .inr Subset.rfl))
  exact hx (down _ hy _ he.le)

end Faces

section Approximation
open Filter Metric
variable {K E J : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

def mass (z : J → I) : ℝ := ∑ j, (z j : ℝ)
def avg (v : J → E) (z : J → I) := Finset.univ.centerMass (fun j => (z j : ℝ)) v

lemma massC : Continuous (mass (J := J)) :=
  continuous_finsetSum _ fun j _ => continuous_subtype_val.comp (continuous_apply j)

lemma avgC (v : J → E) {z : J → I} (hz : 0 < mass z) : ContinuousAt (avg v) z := by
  exact (massC.continuousAt.inv₀ hz.ne').smul
    (continuous_finsetSum _ (fun j _ =>
      (continuous_subtype_val.comp (continuous_apply j)).smul (continuous_const (y := v j)))).continuousAt

lemma avg_mem (v : J → E) {z : J → I} (hz : 0 < mass z)
    {s : Set E} (hs : Convex ℝ s) (hv : ∀ j, z j ≠ 0 → v j ∈ s) :
    avg v z ∈ s := by
  classical
  let w := fun j => (z j : ℝ)
  let t := Finset.univ.filter fun j => z j ≠ 0
  have h : ∑ j ∈ t, w j = mass z := Finset.sum_filter_of_ne fun j _ h e =>
    h (congrArg Subtype.val e)
  have k : ∑ j ∈ t, w j • v j = ∑ j, w j • v j := Finset.sum_filter_of_ne fun j _ h e =>
    h (by simp [w,e])
  have eq : t.centerMass w v = avg v z := by
    unfold avg Finset.centerMass
    rw [h,k]; rfl
  rw [← eq]
  exact hs.centerMass_mem (fun i _ => (z i).property.1) (h.symm ▸ hz)
    fun j hj => hv j (Finset.mem_filter.mp hj).2

/-- Urysohn coordinates supported in W. Some coordinate attains one at each point of B, and every active center approximates e. -/
lemma coords (e : K → E) {B W : Set K} (hb : IsCompact B) (hw : IsOpen W) (bw : B ⊆ W)
    (ce : ContinuousOn e W) {δ : ℝ} (hd : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (c : C(K,J → I)) (v : J → E),
      (∀ x ∈ B, ∃ j, c x j = 1) ∧
      ∀ x j, c x j ≠ 0 → x ∈ W ∧ v j ∈ ball (e x) δ := by
  classical
  have localize (y : B) : ∃ (s : Set K) (f : C(K,I)), IsOpen s ∧ y.val ∈ s ∧
      (∀ x ∈ s, f x = 1) ∧ ∀ x, f x ≠ 0 → x ∈ W ∧ e y ∈ ball (e x) δ := by
    let t := W ∩ e ⁻¹' ball (e y) δ
    have ht : IsOpen t := isOpen_iff_mem_nhds.mpr fun x hx =>
      inter_mem (hw.mem_nhds hx.1) (((ce x hx.1).continuousAt (hw.mem_nhds hx.1)) (isOpen_ball.mem_nhds hx.2))
    obtain ⟨s,hs,hy,st⟩ := normal_exists_closure_subset (isClosed_singleton (x := y.val)) ht
      (singleton_subset_iff.mpr ⟨bw y.property,mem_ball_self hd⟩)
    obtain ⟨f,h0,h1,hf⟩ := exists_continuous_zero_one_of_isClosed ht.isClosed_compl
      isClosed_closure (disjoint_left.mpr fun _ h k => h (st k))
    refine ⟨s,⟨fun x => ⟨f x,hf x⟩,f.continuous.subtype_mk _⟩,hs,hy rfl,
      fun x h => Subtype.ext (h1 (subset_closure h)),?_⟩
    intro x hx
    have h : x ∈ t := by by_contra k; exact hx (Subtype.ext (h0 k))
    exact ⟨h.1,mem_ball'.mpr (mem_ball.mp h.2)⟩
  choose s f hs hy h1 h0 using localize
  obtain ⟨t,ht⟩ := hb.elim_finite_subcover s hs fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hy _⟩
  refine ⟨↥t,inferInstance,⟨fun x j => f j.val x,continuous_pi fun j => (f j.val).continuous⟩,
    fun j => e j.val.val,?_,fun x j => h0 j.val x⟩
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨⟨j,hj⟩,h1 j x h⟩

lemma mass_one {z : J → I} {j} (hj : z j = 1) : 1 ≤ mass z := by
  have h : (z j : ℝ) ≤ mass z :=
    Finset.single_le_sum (f := fun i => (z i : ℝ)) (fun i _ => (z i).property.1) (Finset.mem_univ j)
  rw [hj] at h; exact h

lemma active {z : J → I} (hz : 0 < mass z) : ∃ j, z j ≠ 0 := by
  by_contra! h
  simp [mass,h] at hz

lemma switched {X : Type} [TopologicalSpace X] (o : K) (m : X → ℝ) (f : X → K)
    (cm : Continuous m) (cf : ∀ x, 0 < m x → ContinuousAt f x)
    (off : ∀ x, 0 < m x → m x < 1 → f x = o) :
    Continuous (fun x => if 0 < m x then f x else o) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : 0 < m x
  · exact (cf x h).congr ((isOpen_lt continuous_const cm).eventually_mem h |>.mono
      fun y hy => (ite_eq_left hy).symm)
  · apply continuousAt_const.congr
    filter_upwards [(isOpen_lt cm continuous_const).mem_nhds
      (lt_of_le_of_lt (le_of_not_gt h) zero_lt_one)] with y hy
    split
    · next k => exact (off y k hy).symm
    · rfl

def hull (c : C(K,J → I)) := {z | ∃ x, marks (c x) ⊆ marks z}

lemma hull_cubical (c : C(K,J → I)) : Cubical (hull c) := by
  rintro _ ⟨x,h⟩ y k
  exact ⟨x,h.trans k⟩

def recover (o : K) (v : J → E) (g : E → K) (z : J → I) :=
  if 0 < mass z then g (avg v z) else o

variable (o : K) (e : K → E) (g : E → K) (B W : Set K) (δ : ℝ)
  (c : C(K,J → I)) (v : J → E)

/-- On a face of the cubical hull, positive coordinates come from positive coordinates at the original point. Below mass one the recovered point must be the basepoint. -/
lemma recoverC (h1 : ∀ x ∈ B, ∃ j, c x j = 1)
    (hv : ∀ x j, c x j ≠ 0 → x ∈ W ∧ v j ∈ ball (e x) δ)
    (safe : ∀ x ∈ W, ∀ y ∈ ball (e x) δ, ContinuousAt g y ∧ (x ∉ B → g y = o)) :
    Continuous (fun z : hull c => recover o v g z.val) := by
  have good (z : hull c) (hz : 0 < mass z.val) :
      ContinuousAt g (avg v z.val) ∧ (mass z.val < 1 → g (avg v z.val) = o) := by
    obtain ⟨x,hx⟩ := z.property
    have ha j (hj : z.val j ≠ 0) := hv x j (fun he => hj (hx (a := (j,false)) he))
    obtain ⟨j,hj⟩ := active hz
    obtain ⟨cg,hg⟩ := safe x (ha j hj).1 _ (avg_mem v hz (convex_ball _ _)
      fun i hi => (ha i hi).2)
    refine ⟨cg,fun h => hg fun hb => ?_⟩
    obtain ⟨i,hi⟩ := h1 x hb
    exact h.not_ge (mass_one (j := i) (hx (a := (i,true)) hi))
  exact switched o (fun z : hull c => mass z.val) (fun z => g (avg v z.val))
    (massC.comp continuous_subtype_val)
    (fun z h => ((good z h).1.comp (avgC v h)).comp continuous_subtype_val.continuousAt)
    (fun z h => (good z h).2)

lemma approximate (hd : 0 < δ) (ce : ∀ x ∈ W, ContinuousAt e x)
    (h1 : ∀ x ∈ B, ∃ j, c x j = 1)
    (hv : ∀ x j, c x j ≠ 0 → x ∈ W ∧ v j ∈ ball (e x) δ)
    (safe : ∀ x ∈ W, ∀ y ∈ ball (e x) δ, ContinuousAt g y ∧ (x ∉ B → g y = o))
    (q r : C(K,K)) (hq : ∀ x ∈ W, q x = g (e x)) (off : ∀ x ∉ B, q x = o)
    (hr : ∀ x, r x = recover o v g (c x)) (ho : o ∉ W) :
    r.HomotopicRel q {o} := by
  let a (p : I × K) := (1 - (p.1 : ℝ)) • avg v (c p.2) + (p.1 : ℝ) • e p.2
  let m (p : I × K) := mass (c p.2)
  have inW (x) (h : 0 < mass (c x)) : x ∈ W := by
    obtain ⟨j,hj⟩ := active h
    exact (hv x j hj).1
  have good (p : I × K) (h : 0 < m p) :=
    safe p.2 (inW _ h) (a p) ((convex_ball _ _)
      (avg_mem v h (convex_ball _ _) fun j hj => (hv p.2 j hj).2)
      (mem_ball_self hd) (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _))
  have ca (p : I × K) (h : 0 < m p) : ContinuousAt a p := by
    have ct : ContinuousAt (fun p : I × K => (p.1 : ℝ)) p :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    exact ((continuousAt_const.sub ct).smul
      (((avgC v (z := c p.2) h).comp c.continuous.continuousAt).comp continuous_snd.continuousAt)).add
      (ct.smul ((ce p.2 (inW _ h)).comp continuous_snd.continuousAt))
  have ch := switched o m (g ∘ a) (massC.comp (c.continuous.comp continuous_snd))
    (fun p h => (good p h).1.comp (ca p h)) (fun p h k => (good p h).2 fun hb => by
      obtain ⟨j,hj⟩ := h1 p.2 hb
      exact k.not_ge (mass_one hj))
  refine ⟨⟨⟨⟨_,ch⟩,?_,?_⟩,?_⟩⟩
  · intro x
    simp [m,a,hr,recover]
  · intro x
    change (if 0 < mass (c x) then g (a (1,x)) else o) = q x
    split
    · next h => simp [a,hq x (inW x h)]
    · next h =>
        exact (off x fun hb => by
          obtain ⟨j,hj⟩ := h1 x hb
          exact h (lt_of_lt_of_le zero_lt_one (mass_one hj))).symm
  · rintro t x (hx : x = o); subst x
    have h : ¬ 0 < mass (c o) := fun h => ho (inW o h)
    simp [m,hr,recover,h]

lemma uniformSafe (hw : IsCompact W) (ce : ∀ x ∈ W, ContinuousAt e x)
    (cg : ∀ x ∈ W, ∀ᶠ y in 𝓝 (e x), ContinuousAt g y)
    (hg : ∀ x ∈ W, x ∉ interior B → ∀ᶠ y in 𝓝 (e x), g y = o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, ∀ y ∈ ball (e x) δ,
      ContinuousAt g y ∧ (x ∉ B → g y = o) := by
  let s := {p : K × E | ContinuousAt g (e p.1 + p.2) ∧ (p.1 ∉ B → g (e p.1 + p.2) = o)}
  have h : W ×ˢ ({0} : Set E) ⊆ interior s := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change z = 0 at hz
    subst z
    apply mem_interior_iff_mem_nhds.mpr
    have ct : Tendsto (fun p : K × E => e p.1 + p.2) (𝓝 (x,0)) (𝓝 (e x)) := by
      simpa [Pi.add_def,Function.comp_def] using (((ce x hx).comp (continuous_fst.continuousAt (x := (x,(0 : E))))).add
        continuous_snd.continuousAt).tendsto
    by_cases h : x ∈ interior B
    · filter_upwards [ct.eventually (cg x hx),continuous_fst.continuousAt
        (mem_interior_iff_mem_nhds.mp h)] with p hp hb
      exact ⟨hp,fun hh => (hh hb).elim⟩
    · filter_upwards [ct.eventually (cg x hx),ct.eventually (hg x hx h)] with p hp hb
      exact ⟨hp,fun _ => hb⟩
  obtain ⟨_,V,_,hv,hw',hz,hsub⟩ := generalized_tube_lemma hw isCompact_singleton isOpen_interior h
  obtain ⟨r,hr,hv'⟩ := Metric.isOpen_iff.mp hv _ (hz (mem_singleton _))
  refine ⟨r,hr,fun x hx y hy => ?_⟩
  have a : (x,y - e x) ∈ s := interior_subset (hsub ⟨hw' hx,hv'
    (mem_ball_zero_iff.mpr (by rwa [← dist_eq_norm]))⟩)
  simpa [s] using a

end Approximation

open Filter AtiyahSpec
variable {D E : Type} [TopologicalSpace D] [LocallyCompactSpace D] [T2Space D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximate the identity through a finite union of cube faces, using a Euclidean neighborhood retraction on the finite part and a self-map constant near infinity. -/
theorem viaChart (X : Suspension D) (u : D → E) (cu : Continuous u)
    (b : E → OnePoint D) (cb : ∀ x, ∀ᶠ y in 𝓝 (u x), ContinuousAt b y)
    (left : ∀ x, b (u x) = ↑x)
    (q : C(OnePoint D,OnePoint D)) (hom : (ContinuousMap.id _).HomotopicRel q {∞})
    (near : ∀ᶠ x in 𝓝 (∞ : OnePoint D), q x = ∞) : dominated X.space := by
  classical
  let U := range (OnePoint.some : D → OnePoint D)
  let A := closure {x | q x ≠ ∞}
  have au : A ⊆ U := by
    intro x hx
    cases x with
    | coe x => exact ⟨x,rfl⟩
    | infty => exact False.elim ((mem_closure_iff_frequently.mp hx) (near.mono fun y h hn => hn h))
  have hu : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpen_range
  obtain ⟨V,hV,av,vu⟩ := normal_exists_closure_subset isClosed_closure hu au
  obtain ⟨W,hW,bw,wu⟩ := normal_exists_closure_subset isClosed_closure hu vu
  let e (x : OnePoint D) := x.elim (0 : E) u
  let g := q ∘ b
  have ce (x) (hx : x ∈ closure W) : ContinuousAt e x := by
    obtain ⟨z,rfl⟩ := wu hx
    exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp (cu.continuousAt (x := z))
  have cg (x) (hx : x ∈ closure W) : ∀ᶠ y in 𝓝 (e x), ContinuousAt g y := by
    obtain ⟨z,rfl⟩ := wu hx
    exact (cb z).mono fun y h => q.continuous.continuousAt.comp h
  have hg (x) (hx : x ∈ closure W) (h : x ∉ interior (closure V)) :
      ∀ᶠ y in 𝓝 (e x), g y = ∞ := by
    have ha : x ∉ A := fun k => h (interior_maximal subset_closure hV (av k))
    obtain ⟨z,rfl⟩ := wu hx
    have hc : ContinuousAt b (u z) := (cb z).self_of_nhds
    have hm : b (u z) ∈ Aᶜ := by rw [left]; exact ha
    exact (hc.eventually (isClosed_closure.isOpen_compl.eventually_mem hm)).mono
      fun y hy => by exact not_not.mp fun hh => hy (subset_closure hh)
  obtain ⟨δ,hd,safe⟩ := uniformSafe ∞ e g (closure V) (closure W) isClosed_closure.isCompact ce cg hg
  have ce' (x) (hx : x ∈ W) := ce x (subset_closure hx)
  obtain ⟨J,ins,c,v,h1,hv⟩ := coords e isClosed_closure.isCompact hW bw
    (fun x hx => (ce' x hx).continuousWithinAt) hd
  have hs (x) (hx : x ∈ W) := safe x (subset_closure hx)
  have ho : (∞ : OnePoint D) ∉ W := fun h => by
    obtain ⟨z,hz⟩ := wu (subset_closure h)
    cases hz
  have hz (j) : c ∞ j = 0 := by by_contra h; exact ho (hv _ j h).1
  let i : C(OnePoint D,hull c) := ⟨fun x => ⟨c x,x,Subset.rfl⟩,c.continuous.subtype_mk _⟩
  let r : C(hull c,OnePoint D) := ⟨_,recoverC ∞ e g (closure V) W δ c v h1 hv hs⟩
  have hc := hull_cubical c
  letI : CompactSpace (hull c) := isCompact_iff_compactSpace.mp hc.closed.isCompact
  let L : Spaces.Objects := ⟨based (hull c) (i ∞),
    inferInstanceAs (UCompactlyGeneratedSpace.{0} (hull c)),weakHausdorff_of_t2 (A := hull c)⟩
  have hr : r (i ∞) = ∞ := by
    change recover _ v g (c ∞) = _
    simp [recover,mass,hz]
  refine dominate (L := L) (hc.liftable (i ∞) fun j => .inl (hz j)) ⟨i,rfl⟩ ⟨r,hr⟩ ?_
  refine (approximate ∞ e g (closure V) W δ c v hd ce' h1 hv hs q (r.comp i)
    ?_ ?_ (fun _ => rfl) ho).trans hom.symm
  · intro x hx
    obtain ⟨z,rfl⟩ := wu (subset_closure hx)
    exact congrArg q (left z).symm
  · intro x hx
    by_contra h
    exact hx (subset_closure (av (subset_closure h)))

open CollapseSpec Collapse DiagonalSpec
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData

lemma nearInfinity {L : Set D} (hl : IsCompact L) (q : C(OnePoint D,OnePoint D))
    (hq : q ∞ = ∞) (outsideL : ∀ x ∉ L, q ↑x = ∞) :
    ∀ᶠ x in 𝓝 (∞ : OnePoint D), q x = ∞ := by
  have h := (hl.image OnePoint.continuous_coe).isClosed.isOpen_compl
  filter_upwards [h.mem_nhds OnePoint.infty_notMem_image_coe] with x hx
  cases x with
  | infty => exact hq
  | coe x => exact outsideL x (fun k => hx ⟨x,k,rfl⟩)

/-- A radial compression into a relatively compact disk gives the required self-map by collapse. -/
theorem byShrink [MulAction ℝ D] [ContinuousSMul ℝ D] (X : Suspension D)
    {u : D → E} (hu : IsOpenEmbedding u)
    (R : Radius D) {L : Set D} (hl : IsCompact L) {r : ℝ} (hr : 0 < r)
    (small : ∀ x, R.ρ x < r → x ∈ L) : dominated X.space := by
  have he := shrinking R (inv_nonneg.mpr hr.le)
  have cont := familyContinuous _ he
  let q : C(OnePoint D,OnePoint D) :=
    ⟨collapse (shrink R r⁻¹ 1),cont.comp (continuous_const.prodMk continuous_id)⟩
  refine viaChart X u hu.continuous (inverse u)
    (fun _ => Eventually.of_forall fun _ => (inverse_continuous hu).continuousAt)
    (inside hu.injective) q (isotopy _ he _ q ?_ rfl) (nearInfinity hl q rfl ?_)
  · have e : shrink R r⁻¹ 0 = id := by funext x; simp [shrink]
    rw [e]
    funext p
    cases p with
    | infty => rfl
    | coe x => exact (inside Function.injective_id x).symm
  · intro x hx
    apply outside (e := shrink R r⁻¹ 1) (y := x)
    rintro ⟨z,rfl⟩
    apply hx
    apply small
    have hn := R.nn z
    have h : 0 < 1 + r⁻¹ * R.ρ z := by positivity
    unfold shrink
    rw [show ((1 : I) : ℝ) = 1 from rfl,one_mul,R.scale _ (inv_pos.mpr h),
      inv_mul_eq_div,div_lt_iff₀ h,mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    exact lt_add_of_pos_left _ hr

attribute [local instance] Collapse.normalAction Collapse.normalActionCont

theorem result : CollapseDominationSpec.result := by
  intro n M _ _ S q U _ j _ D X T R
  letI : T2Space M := S.topologicalManifold.hausdorff
  letI : LocallyCompactSpace (NormalTotal S j) := D.emb.locallyCompactSpace
  refine ⟨?_,?_,?_⟩
  · let b : Euclidean q → OnePoint M := OnePoint.map
      (fun v : NormalTotal S j => v.val.1) ∘ inverse (addTube S j D.a)
    have eq : b ∘ addTube S j D.a = fun v => ↑v.val.1 := by
      funext v
      simp [b,inside D.emb.injective]
    have c : Continuous (b ∘ addTube S j D.a) := by
      rw [eq]
      exact OnePoint.continuous_coe.comp continuous_subtype_val.fst
    have cz : Continuous (normalZero S j) :=
      (continuous_id.prodMk continuous_const).subtype_mk _
    refine viaChart X (addTube S j D.a ∘ normalZero S j) (D.emb.continuous.comp cz)
      b ?_ (fun x => congrFun eq (normalZero S j x)) (ContinuousMap.id _)
      (.refl _) (nearInfinity isCompact_univ _ rfl fun _ h => (h trivial).elim)
    intro x
    filter_upwards [D.emb.isOpen_range.mem_nhds (mem_range_self (normalZero S j x))] with y hy
    obtain ⟨v,rfl⟩ := hy
    exact D.emb.continuousAt_iff.mp (c.continuousAt (x := v))
  · have cz : Continuous (normalZero S j) :=
      (continuous_id.prodMk continuous_const).subtype_mk _
    obtain ⟨L,hl,hz,_⟩ := exists_compact_between (isCompact_range cz) isOpen_univ (subset_univ _)
    obtain ⟨O,hO,eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := L))
    have incl : (univ : Set M) ×ˢ ({0} : Set (Euclidean q)) ⊆ O := by
      rintro ⟨x,y⟩ ⟨_,hy⟩
      change y = 0 at hy
      subst y
      change normalZero S j x ∈ Subtype.val ⁻¹' O
      rw [eq]
      exact hz (mem_range_self x)
    obtain ⟨A,B,_,hb,ha,h0,hsub⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hO incl
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hb _ (h0 (mem_singleton _))
    refine byShrink T D.emb (normalRadius S j) hl hr fun v hv => interior_subset ?_
    rw [← eq]
    exact hsub ⟨ha trivial,hs (mem_ball_zero_iff.mpr hv)⟩
  · let N : Radius (Euclidean q) := ⟨norm,continuous_norm,norm_nonneg,fun a ha z => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]⟩
    exact byShrink R IsOpenEmbedding.id N (isCompact_closedBall 0 1) one_pos
      fun x hx => mem_closedBall_zero_iff.mpr hx.le

end IndexGeometry.TOP05.CollapseDomination
