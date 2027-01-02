import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEquivLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomWeak
noncomputable section
open Topology Set
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomWeak.Mesh
open P202.Cellular P202.Topology.DiskCylinder
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Grid where
  S : Set I
  fin : S.Finite
  zero : 0 ∈ S
  one : 1 ∈ S
  lo : I → I
  hi : I → I
  left : ∀ t, IsGreatest (S ∩ Iic t) (lo t)
  right : ∀ t, IsLeast (S ∩ Ici t) (hi t)

theorem gridOf (S : Set I) (fin : S.Finite) (z : 0 ∈ S) (o : 1 ∈ S) :
    ∃ G : Grid, G.S = S := by
  have l (t : I) : ∃ a, IsGreatest (S ∩ Iic t) a := by
    obtain ⟨a,ha,h⟩ := (fin.inter_of_left (Iic t)).exists_maximalFor id _ ⟨0,z,unitInterval.nonneg t⟩
    exact ⟨a,ha,fun b hb => (le_total a b).elim (h hb) id⟩
  have r (t : I) : ∃ a, IsLeast (S ∩ Ici t) a := by
    obtain ⟨a,ha,h⟩ := (fin.inter_of_left (Ici t)).exists_minimalFor id _ ⟨1,o,unitInterval.le_one t⟩
    exact ⟨a,ha,fun b hb => (le_total b a).elim (h hb) id⟩
  choose lo hl using l
  choose hi hh using r
  exact ⟨⟨S,fin,z,o,lo,hi,hl,hh⟩,rfl⟩

variable {J : Type} [Fintype J]
namespace Grid
variable (G : Grid)
def cell (x : J → I) : Set (J → I) := Icc (G.lo ∘ x) (G.hi ∘ x)

omit [Fintype J] in
lemma self (x : J → I) : x ∈ G.cell x :=
  ⟨fun _ => (G.left _).1.2,fun _ => (G.right _).1.2⟩

omit [Fintype J] in
lemma sub {x y : J → I} (h : y ∈ G.cell x) : G.cell y ⊆ G.cell x :=
  Icc_subset_Icc (fun i => (G.left _).2 ⟨(G.left _).1.1,h.1 i⟩)
    (fun i => (G.right _).2 ⟨(G.right _).1.1,h.2 i⟩)

omit [Fintype J] in
lemma fixed {x y : J → I} (h : y ∈ G.cell x) {i} (hi : x i ∈ G.S) : y i = x i :=
  le_antisymm ((h.2 i).trans ((G.right _).2 ⟨hi,le_refl (x i)⟩))
    (((G.left _).2 ⟨hi,le_refl (x i)⟩).trans (h.1 i))

lemma finiteCells : (range (G.cell (J := J))).Finite := by
  let A : Set (J → I) := univ.pi fun _ => G.S
  have ha : A.Finite := Set.Finite.pi fun _ => G.fin
  apply ((ha.prod ha).image (fun p => Icc p.1 p.2)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(G.lo ∘ x,G.hi ∘ x),⟨fun i _ => (G.left _).1.1,fun i _ => (G.right _).1.1⟩,rfl⟩

def Whole (D : Set (J → I)) : Prop := ∀ x ∈ D, G.cell x ⊆ D

omit [Fintype J] in
lemma wholeEq {D : Set (J → I)} (hd : G.Whole D) : ⋃₀ (G.cell '' D) = D := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
    exact hd y hy hx
  · exact fun h => ⟨_,⟨x,h,rfl⟩,G.self x⟩

lemma finiteWhole : {D : Set (J → I) | G.Whole D}.Finite := by
  apply (G.finiteCells.powerset.image sUnion).subset
  exact fun D h => ⟨_,image_subset_range _ _,G.wholeEq h⟩

lemma closed {D : Set (J → I)} (hd : G.Whole D) : IsClosed D := by
  rw [← G.wholeEq hd]
  apply (G.finiteCells.subset (image_subset_range _ _)).isClosed_sUnion
  rintro _ ⟨x,_,rfl⟩
  exact isClosed_Icc

lemma gap (t : I) (u : I) (h : u ∈ G.S) : u ≤ G.lo t ∨ G.hi t ≤ u :=
  (le_total u t).imp (fun e => (G.left t).2 ⟨h,e⟩) (fun e => (G.right t).2 ⟨h,e⟩)

lemma small {δ : ℝ} (h : ∀ x : I, ∃ u ∈ G.S, dist x u < δ/2) (t : I) :
    (G.hi t : ℝ) - G.lo t < δ := by
  let m : I := ⟨((G.hi t : ℝ) + G.lo t)/2,by
    constructor <;> linarith [(G.hi t).property.1,(G.hi t).property.2,
      (G.lo t).property.1,(G.lo t).property.2]⟩
  obtain ⟨u,hu,e⟩ := h m
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt] at e
  dsimp [m] at e
  rcases G.gap t u hu with a|a
  · linarith [show (u : ℝ) ≤ G.lo t from a]
  · linarith [show (G.hi t : ℝ) ≤ u from a]

theorem fine {K U : Set (J → I)} (hk : IsCompact K) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ G : Grid, ∀ x ∈ K, G.cell x ⊆ U := by
  obtain ⟨δ,hd,he⟩ := hk.exists_thickening_subset_open hu h
  obtain ⟨T,_,ht,hc⟩ := (isCompact_univ (X := I)).finite_cover_balls (half_pos hd)
  obtain ⟨G,hg⟩ := gridOf (insert 0 (insert 1 T)) ((ht.insert 1).insert 0)
    (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
  have hs (x : I) : ∃ u ∈ G.S, dist x u < δ/2 := by
    obtain ⟨u,hu,eu⟩ := mem_iUnion₂.mp (hc (mem_univ x))
    exact ⟨u,by rw [hg]; simp [hu],eu⟩
  refine ⟨G,fun x hx y hy => he (Metric.mem_thickening_iff.mpr ⟨x,hx,(dist_pi_lt_iff hd).mpr ?_⟩)⟩
  intro i
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  have hl : (G.lo (x i) : ℝ) ≤ y i := hy.1 i
  have hr : (y i : ℝ) ≤ G.hi (x i) := hy.2 i
  have hl' : (G.lo (x i) : ℝ) ≤ x i := (G.self x).1 i
  have hr' : (x i : ℝ) ≤ G.hi (x i) := (G.self x).2 i
  constructor <;> linarith [G.small hs (x i)]

/-- A cell is a cube on its varying coordinates. Its boundary consists
exactly of the points whose own cells are strictly smaller. -/
lemma chart (x : J → I) :
    ∃ n, ∃ f : C(P202.Cellular.Disk n,J → I), Function.Injective f ∧
      range f = G.cell x ∧ ∀ z, (‖z.val‖ = 1 ↔ G.cell (f z) ⊂ G.cell x) := by
  classical
  let A := {i : J // G.lo (x i) < G.hi (x i)}
  let n := Fintype.card A
  let e := Fintype.equivFin A
  let H (i : A) := iccHomeoI (G.lo (x i.val) : ℝ) (G.hi (x i.val) : ℝ) i.property
  let f (v : Fin n → I) (i : J) : I :=
    if h : G.lo (x i) < G.hi (x i) then
      let w := (H ⟨i,h⟩).symm (v (e ⟨i,h⟩))
      ⟨w.val,(G.lo (x i)).property.1.trans w.property.1,w.property.2.trans (G.hi (x i)).property.2⟩
    else x i
  have fe (v : Fin n → I) (i : A) :
      (f v i.val : ℝ) = ((H i).symm (v (e i))).val := by unfold f; rw [dite_eq_left i.property]
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : G.lo (x i) < G.hi (x i)
    · simp only [f,dite_eq_left h]
      exact (((H ⟨i,h⟩).symm.continuous.comp (show Continuous (fun v : Fin n → I => v (e ⟨i,h⟩)) from continuous_apply _)).subtype_val).subtype_mk _
    · simp only [f,dite_eq_right h]
      exact continuous_const
  have inj : Function.Injective f := by
    intro v w h
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    apply (H i).symm.injective
    apply Subtype.ext
    rw [← fe,← fe,h]
  have mem (v) : f v ∈ G.cell x := by
    have aux (i : J) : f v i ∈ Icc (G.lo (x i)) (G.hi (x i)) := by
      by_cases h : G.lo (x i) < G.hi (x i)
      · simp only [f,dite_eq_left h]
        exact ((H ⟨i,h⟩).symm (v (e ⟨i,h⟩))).property
      · simp only [f,dite_eq_right h]
        exact ⟨(G.self x).1 i,(G.self x).2 i⟩
    exact ⟨fun i => (aux i).1,fun i => (aux i).2⟩
  refine ⟨n,⟨f ∘ cube n,cf.comp (cube n).continuous⟩,inj.comp (cube n).injective,?_,?_⟩
  · apply Subset.antisymm (range_subset_iff.mpr fun z => mem _)
    intro y hy
    let w (i : A) := H i ⟨y i.val,hy.1 i.val,hy.2 i.val⟩
    obtain ⟨z,hz⟩ := (cube n).surjective (w ∘ e.symm)
    refine ⟨z,?_⟩
    change f (cube n z) = y
    rw [hz]
    funext i
    by_cases h : G.lo (x i) < G.hi (x i)
    · apply Subtype.ext
      rw [fe _ ⟨i,h⟩]
      rw [Function.comp_apply,e.symm_apply_apply]; unfold w; rw [Homeomorph.symm_apply_apply]
    · simp only [f,dite_eq_right h]
      exact le_antisymm (((G.self x).2 i).trans ((le_of_not_gt h).trans (hy.1 i)))
        ((hy.2 i).trans ((le_of_not_gt h).trans ((G.self x).1 i)))
  intro z
  rw [← cube_boundary]
  let v := cube n z
  change (∃ j, v j = 0 ∨ v j = 1) ↔ G.cell (f v) ⊂ G.cell x
  have form (i : A) : (f v i.val : ℝ) =
      ((G.hi (x i.val) : ℝ) - G.lo (x i.val)) * (v (e i) : ℝ) + G.lo (x i.val) := fe v i
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    have hs : f v i.val ∈ G.S := by
      have he := form i
      rcases hj with h|h
      · rw [h,show ((0 : I) : ℝ) = 0 from rfl,mul_zero,zero_add] at he
        rw [show f v i.val = G.lo (x i.val) from Subtype.ext he]
        exact (G.left _).1.1
      · rw [h,show ((1 : I) : ℝ) = 1 from rfl,mul_one,sub_add_cancel] at he
        rw [show f v i.val = G.hi (x i.val) from Subtype.ext he]
        exact (G.right _).1.1
    refine ⟨G.sub (mem v),fun hh => ?_⟩
    have hx := G.fixed (hh (G.self x)) hs
    have hxs : x i.val ∈ G.S := hx.symm ▸ hs
    exact (not_le.mpr i.property) (((G.right _).2 ⟨hxs,le_refl (x i.val)⟩).trans
      ((G.left _).2 ⟨hxs,le_refl (x i.val)⟩))
  · intro hs
    by_contra hn
    apply hs.2
    apply Icc_subset_Icc
    · intro j
      change G.lo (f v j) ≤ G.lo (x j)
      rcases G.gap (x j) _ (G.left (f v j)).1.1 with h|h
      · exact h
      by_contra ne
      let i : A := ⟨j,(lt_of_not_ge ne).trans_le (show G.lo (f v j) ≤ G.hi (x j) from
        le_trans (G.left _).1.2 ((mem v).2 j))⟩
      have q : (G.hi (x i.val) : ℝ) ≤ f v i.val := h.trans (G.left _).1.2
      have l : (G.lo (x i.val) : ℝ) < G.hi (x i.val) := i.property
      have u : (v (e i) : ℝ) < 1 := lt_of_le_of_ne (v _).property.2
        (fun e' => hn ⟨e i,.inr (Subtype.ext e')⟩)
      nlinarith [form i]
    · intro j
      change G.hi (x j) ≤ G.hi (f v j)
      rcases G.gap (x j) _ (G.right (f v j)).1.1 with h|h
      · by_contra ne
        let i : A := ⟨j,(show G.lo (x j) ≤ G.hi (f v j) from
          le_trans ((mem v).1 j) (G.right _).1.2).trans_lt (lt_of_not_ge ne)⟩
        have q : (f v i.val : ℝ) ≤ G.lo (x i.val) := le_trans (G.right _).1.2 h
        have l : (G.lo (x i.val) : ℝ) < G.hi (x i.val) := i.property
        have u : 0 < (v (e i) : ℝ) := lt_of_le_of_ne (v _).property.1
          (fun e' => hn ⟨e i,.inl (Subtype.ext e'.symm)⟩)
        nlinarith [form i]
      · exact h

end Grid

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

def DiskLift (p : C(Y,Z)) : Prop :=
  ∀ n (b : C(P202.Cellular.Disk n,Z)) (a : C(P202.Cellular.Sphere n,Y)),
    (∀ s, p (a s) = b (boundaryInclusion n s)) →
    ∃ l : C(P202.Cellular.Disk n,Y), (∀ x, p (l x) = b x) ∧
      ∀ s, l (boundaryInclusion n s) = a s

lemma extendCell {p : C(Y,Z)} (hp : DiskLift p)
    (G : Grid) (x : J → I) (D : Set (J → I)) (hd : G.Whole D)
    (hbd : ∀ y ∈ G.cell x, y ∈ D ↔ G.cell y ⊂ G.cell x)
    {b : (J → I) → Z} (hb : ContinuousOn b (G.cell x))
    {a : (J → I) → Y} (ha : ContinuousOn a D) (he : ∀ y ∈ D, p (a y) = b y) :
    ∃ l : (J → I) → Y, ContinuousOn l (D ∪ G.cell x) ∧
      (∀ y ∈ D ∪ G.cell x, p (l y) = b y) ∧ ∀ y ∈ D, l y = a y := by
  obtain ⟨n,f,hf,hr,hq⟩ := G.chart x
  have mem (z) : f z ∈ G.cell x := hr ▸ (mem_range_self z : f z ∈ range f)
  have side (s : P202.Cellular.Sphere n) : f (boundaryInclusion n s) ∈ D := by
    rw [hbd _ (mem _),← hq]
    exact mem_sphere_zero_iff_norm.mp s.property
  let B : C(P202.Cellular.Disk n,Z) := ⟨_,hb.comp_continuous f.continuous mem⟩
  let A : C(P202.Cellular.Sphere n,Y) := ⟨_,ha.comp_continuous
    (f.continuous.comp (continuous_subtype_val.subtype_mk
      (fun s : P202.Cellular.Sphere n => (boundaryInclusion n s).property))) side⟩
  obtain ⟨l,hl,hl'⟩ := hp n B A (fun s => he _ (side s))
  let g := Function.extend f l a
  have eg (z) : g (f z) = l z := hf.extend_apply _ _ _
  have ea (y) (hy : y ∈ D) : g y = a y := by
    by_cases hy' : y ∈ range f
    · obtain ⟨z,rfl⟩ := hy'
      have hz := (hq z).mpr ((hbd _ (mem z)).mp hy)
      rw [eg]
      exact hl' ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
    exact Function.extend_apply' _ _ _ hy'
  have cg : ContinuousOn g (G.cell x) := by
    rw [← hr,continuousOn_iff_continuous_domRestrict]
    have c := f.continuous.rangeFactorization
    apply (c.isClosedMap.isQuotientMap c rangeFactorization_surjective).continuous_iff.mpr
    exact l.continuous.congr (fun z => (eg z).symm)
  refine ⟨g,(ha.congr ea).union_of_isClosed cg (G.closed hd) isClosed_Icc,?_,ea⟩
  rintro y (hy|hy)
  · rw [ea _ hy,he _ hy]
  rw [← hr] at hy
  obtain ⟨z,rfl⟩ := hy
  rw [eg]
  exact hl z

/-- Disk lifting on a compact part of an open cubical domain, relative
to any union of coordinate faces. No CW assumption on the target. -/
theorem liftCompact {p : C(Y,Z)} (hp : DiskLift p)
    {K U F : Set (J → I)} (hk : IsCompact K) (hu : IsOpen U) (h : K ⊆ U)
    (hf : ∀ G : Grid, G.Whole F)
    {b : (J → I) → Z} (hb : ContinuousOn b U)
    {a : (J → I) → Y} (ha : ContinuousOn a (U ∩ F))
    (he : ∀ y ∈ U ∩ F, p (a y) = b y) :
    ∃ l : (J → I) → Y, ContinuousOn l K ∧
      (∀ y ∈ K, p (l y) = b y) ∧ ∀ y ∈ K ∩ F, l y = a y := by
  obtain ⟨G,hG⟩ := Grid.fine hk hu h
  let V := {x : J → I | G.cell x ⊆ U}
  have hv : G.Whole V := fun _ hx _ hy => (G.sub hy).trans hx
  have vu : V ⊆ U := fun x hx => hx (G.self x)
  let T := {D : Set (J → I) | G.Whole D ∧ D ⊆ V ∧ V ∩ F ⊆ D ∧
    ∃ l : (J → I) → Y, ContinuousOn l D ∧
      (∀ y ∈ D, p (l y) = b y) ∧ ∀ y ∈ V ∩ F, l y = a y}
  have init : V ∩ F ∈ T := by
    have sm : V ∩ F ⊆ U ∩ F := fun _ h => ⟨vu h.1,h.2⟩
    exact ⟨fun x hx y hy => ⟨hv x hx.1 hy,hf G x hx.2 hy⟩, inter_subset_left,
      Subset.rfl,a,ha.mono sm,fun y hy => he y (sm hy),fun _ _ => rfl⟩
  have ft : T.Finite := G.finiteWhole.subset fun _ hx => hx.1
  obtain ⟨D,⟨hd,dv,di,l,cl,el,al⟩,maxD⟩ := ft.exists_maximalFor id _ ⟨_,init⟩
  suffices kv : K ⊆ D from ⟨l,cl.mono kv,fun y hy => el _ (kv hy),
    fun y hy => al y ⟨hG y hy.1,hy.2⟩⟩
  intro y hy
  by_contra hn
  let W := G.cell '' (V \ D)
  have fw : W.Finite := G.finiteCells.subset (image_subset_range _ _)
  obtain ⟨_,⟨x,⟨hx,nx⟩,rfl⟩,mi⟩ := fw.exists_minimalFor id _
    ⟨_,y,⟨hG y hy,hn⟩,rfl⟩
  have bd (z) (hz : z ∈ G.cell x) : z ∈ D ↔ G.cell z ⊂ G.cell x := by
    constructor
    · exact fun hzd => ⟨G.sub hz,fun h' => nx (hd z hzd (h' (G.self x)))⟩
    intro lt
    by_contra nz
    exact lt.2 (mi (j := G.cell z) ⟨z,⟨hv _ hx hz,nz⟩,rfl⟩ lt.1)
  obtain ⟨g,cg,eg,ag⟩ := extendCell hp G x D hd bd (hb.mono hx) cl el
  have mem : D ∪ G.cell x ∈ T := by
    refine ⟨?_,union_subset dv (hv x hx),di.trans subset_union_left,g,cg,eg,
      fun z hz => (ag z (di hz)).trans (al z hz)⟩
    rintro z (hz|hz)
    · exact (hd _ hz).trans subset_union_left
    exact (G.sub hz).trans subset_union_right
  exact nx (maxD mem (show D ⊆ D ∪ G.cell x from subset_union_left)
    (show x ∈ D ∪ G.cell x from Or.inr (G.self x)))

end IndexGeometry.TOP05.ThomWeak.Mesh
end

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomWeak
open ThomFunctorSpec BottSpaceSpec ThomLevels ThomFunctor
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem cylinderReduction : ThomWeakSpec.cylinderReduction := by
  intro B M inst D c P Q j s e z hs hj comm closed cover final F a ha
  have h := unions M D c P Q j s e z hs hj comm closed cover final
  let b : F ≅ D ⋙ L := NatIso.ofComponents a
    (fun f => Telescope.natural (F := F) (G := D ⋙ L) (fun i => (a i).hom) ha f)
  let d := (Cocone.precompose b.hom).obj (L.mapCocone c)
  refine ⟨d,Telescope.transfer h b (Iso.refl _) ?_,L.mapIso z,?_⟩
  · intro i
    exact congrArg (fun k => (a i).hom ≫ k) (Category.comp_id (L.map (c.ι.app i)))
  · intro i
    exact Category.assoc (a i).hom (L.map (c.ι.app i)) (L.map z.hom)

open Charts
variable {r N M : ℕ}

def radius (v : Std ℂ r) : ℝ := ‖eu v‖

theorem radius_eq {A : Utower} {a : Frame ℂ r N} {b : Frame ℂ r M} {v w}
    (h : A.rep a v = A.rep b w) : radius v = radius w := by
  have e := ThomRing.common A h
  have hv : a.eval v = b.eval w := congrArg (fun z => z.vector.val) e
  have he : inner ℂ (eu v) (eu v) = inner ℂ (eu w) (eu w) := by
    rw [eu_pair,eu_pair,← finitePair (extend (WithTop.coe_le_coe.mpr (Nat.le_add_right N M)) a),
      ← finitePair (extend (WithTop.coe_le_coe.mpr (Nat.le_add_left M N)) b)]
    simp only [extend,hv]
  unfold radius
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),he,← norm_eq_sqrt_re_inner]

open Set
def scale (s : ℝ) (v : Std ℂ r) := (↑s : ℂ) • v

lemma scale_radius {s : ℝ} (hs : 0 ≤ s) (v : Std ℂ r) :
    radius (scale s v) = s * radius v := by
  rw [radius,scale,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,radius]

lemma scale_mul {s t : ℝ} (h : s * t = 1) (v : Std ℂ r) :
    scale s (scale t v) = v := by
  simp [scale,smul_smul,h]

def expand (t : I) (v : Std ℂ r) := scale (1 - t.val * radius v)⁻¹ v
def shrink (t : I) (v : Std ℂ r) := scale (1 + t.val * radius v)⁻¹ v
def cut (t : I) (v : OnePoint (Std ℂ r)) : OnePoint (Std ℂ r) :=
  v.elim ∞ fun w => if t.val * radius w < 1 then OnePoint.some (expand t w) else ∞

lemma cut_some (t : I) (v : Std ℂ r) :
    cut t (OnePoint.some v) = if t.val * radius v < 1 then OnePoint.some (expand t v) else ∞ := rfl

lemma cut_shrink (t : I) (v : Std ℂ r) : cut t (OnePoint.some (shrink t v)) = OnePoint.some v := by
  have hp : 0 < 1 + t.val * radius v := by
    have ht : 0 ≤ t.val := t.property.1
    unfold radius
    positivity
  rw [cut_some]
  have hh : 1 - t.val * radius (shrink t v) = (1 + t.val * radius v)⁻¹ := by
    rw [shrink,scale_radius (inv_pos.mpr hp).le]
    field_simp
    ring
  rw [ite_eq_left (sub_pos.mp (hh.symm ▸ inv_pos.mpr hp : 0 < 1 - t.val * radius (shrink t v))),
    expand,hh,inv_inv,shrink,scale_mul (mul_inv_cancel₀ hp.ne')]

lemma shrink_expand (t : I) (v : Std ℂ r) (h : t.val * radius v < 1) :
    shrink t (expand t v) = v := by
  have hp := sub_pos.mpr h
  have hh : 1 + t.val * radius (expand t v) = (1 - t.val * radius v)⁻¹ := by
    rw [expand,scale_radius (inv_pos.mpr hp).le]
    field_simp
    ring
  rw [shrink,hh,inv_inv,expand,scale_mul (mul_inv_cancel₀ hp.ne')]

lemma continuous_cut (r : ℕ) :
    Continuous (fun z : I × OnePoint (Std ℂ r) => cut z.1 z.2) := by
  let V := Std ℂ r
  let i := Prod.map (@id I) (@OnePoint.some V)
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  let j := fun z : I × Std ℂ r => (z.1,OnePoint.some (shrink z.1 z.2))
  have cj : Continuous j := by
    have hp (z : I × Std ℂ r) : 1 + z.1.val * radius z.2 ≠ 0 := by
      have h : 0 ≤ z.1.val := z.1.property.1
      unfold radius
      positivity
    exact continuous_fst.prodMk (OnePoint.continuous_coe.comp
      ((Complex.continuous_ofReal.comp ((continuous_const.add
        (continuous_fst.subtype_val.mul (eu.continuous.comp continuous_snd).norm)).inv₀ hp)).smul
          continuous_snd))
  let f := fun z : I × OnePoint (Std ℂ r) => cut z.1 z.2
  apply continuous_def.mpr
  intro U hu
  by_cases h : ∞ ∈ U
  · apply isClosed_compl_iff.mp
    have e : (f ⁻¹' U)ᶜ = j '' (univ ×ˢ ((@OnePoint.some V) ⁻¹' U)ᶜ) := by
      ext ⟨t,v⟩
      constructor
      · change cut t v ∉ U → _
        induction v using OnePoint.rec with
        | infty => exact fun k => (k h).elim
        | coe v =>
          rw [cut_some]
          split
          next hv =>
            intro k
            exact ⟨(t,expand t v),⟨trivial,k⟩,Prod.ext rfl (congrArg OnePoint.some
              (shrink_expand t v hv))⟩
          next => exact fun k => (k h).elim
      · rintro ⟨⟨s,w⟩,⟨_,hw⟩,he⟩
        change f (t,v) ∉ U
        rw [← he]
        change cut s (OnePoint.some (shrink s w)) ∉ U
        rw [cut_shrink]
        exact hw
    change IsClosed (f ⁻¹' U)ᶜ
    rw [e]
    exact ((isCompact_univ.prod ((OnePoint.isOpen_iff_of_mem h).mp hu).2).image cj).isClosed
  let S := {z : I × Std ℂ r | z.1.val * radius z.2 < 1}
  have hs : IsOpen S := isOpen_lt
    (continuous_fst.subtype_val.mul (eu.continuous.comp continuous_snd).norm) continuous_const
  let g := fun z : I × Std ℂ r => OnePoint.some (expand z.1 z.2)
  have cg : ContinuousOn g S := by
    have hc : Continuous (fun z : I × Std ℂ r => 1 - z.1.val * radius z.2) :=
      continuous_const.sub (continuous_fst.subtype_val.mul (eu.continuous.comp continuous_snd).norm)
    exact OnePoint.continuous_coe.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hc.continuousOn.inv₀
        fun z hz => (sub_pos.mpr hz).ne')).smul continuous_snd.continuousOn)
  have e : f ⁻¹' U = i '' (S ∩ g ⁻¹' U) := by
    ext ⟨t,v⟩
    constructor
    · change cut t v ∈ U → _
      induction v using OnePoint.rec with
      | infty => exact fun k => (h k).elim
      | coe v =>
        rw [cut_some]
        split
        next hv => exact fun k => ⟨(t,v),⟨hv,k⟩,rfl⟩
        next => exact fun k => (h k).elim
    · rintro ⟨⟨s,w⟩,⟨hw,hg⟩,he⟩
      rw [← he]
      change cut s (OnePoint.some w) ∈ U
      rw [cut_some,ite_eq_left (show s.val * radius w < 1 from hw)]
      exact hg
  change IsOpen (f ⁻¹' U)
  rw [e]
  exact hi.isOpenMap _ (cg.isOpen_inter_preimage hs hu)

def act (A : Utower) (t : I) (a : Frame ℂ r N) (v : Std ℂ r) : A.level r :=
  if t.val * radius v < 1 then A.rep a (expand t v) else A.pt r

lemma act_eq {A : Utower} {a : Frame ℂ r N} {b : Frame ℂ r M} {v w}
    (h : A.rep a v = A.rep b w) (t : I) : act A t a v = act A t b w := by
  have e := ThomRing.common A h
  have hv : a.eval v = b.eval w := congrArg (fun z => z.vector.val) e
  have hb : LinearMap.range a.eval = LinearMap.range b.eval :=
    congrArg (fun z => z.base.space) e
  unfold act expand scale
  rw [radius_eq h]
  split
  · rw [← ThomRing.extend_rep A (Nat.le_add_right N M) a,
        ← ThomRing.extend_rep A (Nat.le_add_left M N) b]
    apply ThomRing.equalComplex hb
    simp only [extend,map_smul,hv]
  · rfl

def ball (A : Utower) (r : ℕ) : Set (A.level r) :=
  {y | ∃ N, ∃ a : Frame ℂ r N, ∃ v, y = A.rep a v ∧ radius v ≤ 1}

lemma offBall (A : Utower) (r : ℕ) : A.pt r ∉ ball A r := by
  rintro ⟨N,a,v,e,_⟩
  exact ThomRing.rep_ne A a v e.symm

def frameEval (r N : ℕ) (z : Frame ℂ r N × OnePoint (Std ℂ r)) : OnePoint (Utotal r N) :=
  OnePoint.map (fun x => evaluate (z.1,x)) z.2

lemma contEval (A : Utower) (r N : ℕ) : Continuous (frameEval r N) := by
  let := A.haus r N
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let : T2Space (Frame ℂ r N) := frameHausdorff
  exact properFamily _ (properEvaluation (Models.standard ℂ r N) inferInstance)

lemma closedBall (A : Utower) (r : ℕ) : IsClosed (ball A r) := by
  apply ((A.U r).finalTopology _).mpr
  intro N
  let := A.haus r N
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let K := Metric.closedBall (0 : Euc ℂ r) 1
  let f := fun z : Frame ℂ r N × Euc ℂ r => frameEval r N (z.1,OnePoint.some (eu.symm z.2))
  have cf : Continuous f := (contEval A r N).comp (continuous_fst.prodMk
    (OnePoint.continuous_coe.comp (eu.symm.continuous.comp continuous_snd)))
  have eq : (A.U r).inc N ⁻¹' ball A r = f '' (univ ×ˢ K) := by
    ext z
    constructor
    · intro hz
      induction z using OnePoint.rec with
      | infty =>
        change (A.U r).inc N ∞ ∈ ball A r at hz
        rw [A.basedInc] at hz
        exact (offBall A r hz).elim
      | coe z =>
        obtain ⟨⟨a,v⟩,rfl⟩ := evaluationOnto r N z
        obtain ⟨M,b,w,e,h⟩ := hz
        have he : A.rep a v = A.rep b w := e
        refine ⟨(a,eu v),⟨trivial,?_⟩,?_⟩
        · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (radius_eq he).le.trans h)
        · change OnePoint.some (evaluate (a,eu.symm (eu v))) = _
          rw [eu.symm_apply_apply]
    · rintro ⟨⟨a,w⟩,⟨_,h⟩,rfl⟩
      refine ⟨N,a,eu.symm w,rfl,?_⟩
      change w ∈ Metric.closedBall (0 : Euc ℂ r) 1 at h
      simpa [radius,Metric.mem_closedBall] using h
  rw [eq]
  exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image cf).isClosed

lemma universalCut (A : Utower) (r : ℕ) :
    ∃ f : C(I × A.level r,A.level r), (∀ t, f (t,A.pt r) = A.pt r) ∧
      ∀ t N (a : Frame ℂ r N) v, f (t,A.rep a v) = act A t a v := by
  have ex (t : I) (y : A.level r) : ∃ z : A.level r, (y = A.pt r → z = A.pt r) ∧
      ∀ N (a : Frame ℂ r N) v, y = A.rep a v → z = act A t a v := by
    rcases ThomRing.level_cases A evaluationOnto y with e|⟨N,a,v,rfl⟩
    · exact ⟨_,fun _ => rfl,fun _ a v h => (ThomRing.rep_ne A a v (h.symm.trans e)).elim⟩
    exact ⟨_,fun h => (ThomRing.rep_ne A a v h).elim,fun _ _ _ h => act_eq h t⟩
  choose f pt rep using ex
  have finite (N : ℕ) : Continuous (fun z : I × OnePoint (Utotal r N) =>
      f z.1 ((A.U r).inc N z.2)) := by
    let := A.haus r N
    let : CompactSpace (Frame ℂ r N) := frameCompact
    rcases isEmpty_or_nonempty (Frame ℂ r N) with he|⟨a⟩
    · apply (continuous_const (y := A.pt r)).congr
      rintro ⟨t,v⟩
      induction v using OnePoint.rec with
      | infty => exact (pt t _ (A.basedInc r N)).symm
      | coe v => exact (he.false ((evaluationOnto r N v).choose.1)).elim
    have onto : Function.Surjective (frameEval r N) := by
      intro z
      induction z using OnePoint.rec with
      | infty => exact ⟨(Classical.choice a,∞),rfl⟩
      | coe z =>
        obtain ⟨⟨b,w⟩,rfl⟩ := evaluationOnto r N z
        exact ⟨(b,OnePoint.some w),rfl⟩
    have c := contEval A r N
    apply (c.isClosedMap.isQuotientMap c onto).continuous_lift_prod_right
    have cc : Continuous (fun z : I × Frame ℂ r N × OnePoint (Std ℂ r) =>
        (A.U r).inc N (frameEval r N (z.2.1,cut z.1 z.2.2))) :=
      ((A.U r).emb N).continuous.comp (c.comp (continuous_snd.fst.prodMk
        ((continuous_cut r).comp (continuous_fst.prodMk continuous_snd.snd))))
    apply cc.congr
    rintro ⟨t,b,w⟩
    induction w using OnePoint.rec with
    | infty => exact (A.basedInc r N).trans (pt t _ (A.basedInc r N)).symm
    | coe w =>
      change (A.U r).inc N (frameEval r N (b,cut t (OnePoint.some w))) = f t (A.rep b w)
      rw [cut_some,rep t _ N b w rfl,act]
      split
      · rfl
      · exact A.basedInc r N
  let g : A.level r → C(I,A.level r) := fun y =>
    ⟨fun t => f t y,by
      obtain ⟨N,v,hv⟩ := (A.U r).cover y
      subst y
      exact (finite N).comp (continuous_id.prodMk continuous_const)⟩
  have cg : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply ((A.U r).finalTopology _).mpr
    intro N
    exact hS.preimage (ContinuousMap.continuous_of_continuous_uncurry (g ∘ (A.U r).inc N)
      ((finite N).comp continuous_swap))
  exact ⟨⟨fun z => f z.1 z.2,(cg.comp continuous_snd).eval continuous_fst⟩,
    fun t => pt _ _ rfl,fun t N a v => rep _ _ N a v rfl⟩

theorem compactComparison : ThomWeakSpec.compactComparison := by
  intro B P A r
  obtain ⟨f,hp,ha⟩ := universalCut A r
  have res (t : I) (x : P.X) (y : A.level r) (h : Supports P A r x y) :
      Supports P A r x (f (t,y)) := by
    rcases h with e|⟨N,a,v,hx,e⟩
    · exact .inl (by rw [e,hp])
    rw [e,ha,act]
    split
    · exact .inr ⟨N,a,_,hx,rfl⟩
    · exact .inl rfl
  obtain ⟨H,pt,eq⟩ := liftLevel (P := P) (Q := P) (A := A) (r := r) (s := r)
    .snd f hp res
  refine ⟨H,?_,pt,fun t x y h => ⟨_,_,eq t x y h⟩,?_⟩
  · intro z
    rcases levelCases z with h|⟨x,y,k,rfl⟩
    · rw [h,pt]
    have e : f (0,y) = y := by
      rcases ThomRing.level_cases A evaluationOnto y with h|⟨N,a,v,rfl⟩
      · rw [h,hp]
      rw [ha]
      simp [act,expand,scale]
    rw [eq]
    exact (show ∀ w h, w = y → mk P A r x w h = mk P A r x y k from
      fun _ _ h => by subst_vars; rfl) _ _ e
  · intro X top c g
    obtain ⟨K,hK,mem,lift⟩ := compactParameters g (ball A r) (closedBall A r) (offBall A r)
    refine ⟨K,hK,?_,lift⟩
    intro z
    rcases levelCases (g z) with e|⟨x,y,k,e⟩
    · exact .inl (by rw [e,pt])
    by_cases hy : y ∈ ball A r
    · exact .inr ⟨x,mem z x y k e hy,_,_,by rw [e]; exact eq 1 x y k⟩
    left
    rw [e,eq]
    apply q_pt (z := .inl ⟨(x,f (1,y)),res 1 x y k⟩)
    change f (1,y) = A.pt r
    rcases ThomRing.level_cases A evaluationOnto y with h|⟨N,a,v,rfl⟩
    · rw [h,hp]
    have hv : ¬radius v ≤ 1 := fun h => hy ⟨N,a,v,rfl,h⟩
    rw [ha,act,ite_eq_right]
    simpa using (not_lt.mpr (le_of_not_ge hv))

variable {B : BU} {P Q : Base B} {A : Utower}

def onSet (P : Base B) (K : Set P.X) : Base B :=
  ⟨K,P.f.comp ⟨Subtype.val,continuous_subtype_val⟩⟩

def includeSet (P : Base B) (K : Set P.X) : ThomFunctorSpec.Over (onSet P K) P :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩

/-- A single compact approximation works for a whole family. In particular
the domain can be an interval times a cube, with any chosen relative locus. -/
theorem compactFactor {X : Type} [TopologicalSpace X] [CompactSpace X]
    (g : C(X,level P A r)) :
    ∃ (K : Set P.X) (_ : IsCompact K)
      (m : BasedMap (level (onSet P K) A r) (level P A r))
      (l : C(X,level (onSet P K) A r)),
      Acts (includeSet P K) m ∧
      g.HomotopicRel (m.hom.comp l) {x | g x = (level P A r).point} ∧
      (∀ x, g x = (level P A r).point → l x = (level (onSet P K) A r).point) ∧
      ∃ n, ∀ s, n ≤ s → ∃ b : C(K,Plane ℂ s ⊤), ∀ x, B.tower.inc s (b x) = P.f x.val := by
  obtain ⟨H,h0,hp,_,hc⟩ := compactComparison P A r
  obtain ⟨K,hK,hs,hl⟩ := hc g
  obtain ⟨m,hm⟩ := push (includeSet P K) A r
  have emb := closedLevel (u := includeSet P K) hK.isClosed.isClosedEmbedding_subtypeVal
    hm (closedQuotient P A r)
  have ex (z : X) : ∃ w, m w = H (1,g z) := by
    rcases hs z with e|⟨x,hx,y,h,e⟩
    · exact ⟨_,m.point_eq.trans e.symm⟩
    exact ⟨mk (onSet P K) A r ⟨x,hx⟩ y h,(hm ⟨x,hx⟩ y h).choose_spec.trans e.symm⟩
  choose l he using ex
  have cl : Continuous l := emb.isEmbedding.continuous_iff.mpr
    ((H.continuous.comp (continuous_const.prodMk g.continuous)).congr (fun x => (he x).symm))
  refine ⟨K,hK,m,⟨l,cl⟩,hm,⟨?_⟩,?_,hl⟩
  · exact { toFun := fun z => H (z.1,g z.2)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
            map_zero_left := fun _ => h0 _
            map_one_left := fun x => (he x).symm
            prop' := fun t x hx => by
              change g x = (level P A r).point at hx
              change H (t,g x) = g x
              rw [hx,hp] }
  · intro x hx
    apply emb.injective
    exact (he x).trans (by rw [hx,hp]; exact m.point_eq.symm)

open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs

/-- Every homotopy class at an even stage already comes from the
restriction to some compact subspace of the base. -/
theorem compactPi (M : Realization B) (P : Base B) (r n : ℕ)
    (x : HomotopyGroup.Pi (n+2) (level P M.A r) (level P M.A r).point) :
    ∃ K : Set P.X, IsCompact K ∧
      ∃ m : BasedMap (level (onSet P K) M.A r) (level P M.A r),
        Acts (includeSet P K) m ∧ x ∈ Set.range (piMap m n) := by
  refine Quotient.inductionOn x fun p => ?_
  obtain ⟨K,hK,m,l,hm,⟨H⟩,hl,_⟩ := compactFactor (P := P) (A := M.A) (r := r) p.val
  let q : CubicalLoop (n+2) (level (onSet P K) M.A r) :=
    ⟨l,fun v hv => hl v (p.property v hv)⟩
  refine ⟨K,hK,m,hm,Quotient.mk' q,Eq.symm (Quotient.sound ?_)⟩
  exact ⟨⟨H.toHomotopy,fun t v hv => H.eq_fst t (p.property v hv)⟩⟩

private theorem rangeCongr {U V U' V' : BasedSpace.{0}} {f : BasedMap U V}
    {g : BasedMap U' V'} (a : U = U') (b : V = V') (h : HEq f g) (n : ℕ)
    (x : HomotopyGroup.Pi (n+2) V V.point)
    (hx : b ▸ x ∈ Set.range (piMap g n)) :
    x ∈ Set.range (piMap f n) := by
  subst U V
  cases h
  exact hx

theorem compactEven (M : Realization B) (P : Base B) (r n : ℕ)
    (x : HomotopyGroup.Pi (n+2) ((M.obj P).E.obj.stage (2*r))
      ((M.obj P).E.obj.stage (2*r)).point) :
    ∃ K : Set P.X, IsCompact K ∧
      x ∈ Set.range (piMap ((M.map (includeSet P K)).hom.level (2*r)) n) := by
  have b := ((M.obj P).stages r).1
  let y : HomotopyGroup.Pi (n+2) (level P M.A r) (level P M.A r).point := b ▸ x
  obtain ⟨K,hK,m,hm,hx⟩ := compactPi M P r n y
  obtain ⟨g,hg,_,ag⟩ := M.formula (includeSet P K) r
  rw [acts_unique hm ag] at hx
  exact ⟨K,hK,rangeCongr ((M.obj (onSet P K)).stages r).1 b hg n x hx⟩

/-- Compact representatives in the stable group, without a countability
or compact exhaustion hypothesis on the base. -/
theorem compactStable (M : Realization B) (P : Base B) (j : ℤ)
    (x : stablePi (M.obj P).E.obj j) :
    ∃ K : Set P.X, IsCompact K ∧
      x ∈ Set.range (stablePiMap (M.map (includeSet P K)).hom j) := by
  let E := (M.obj P).E
  let D := stablePiDiagram E.obj j
  obtain ⟨i,v,rfl⟩ := Concrete.colimit_exists_rep D x
  let k := (evenIndex j).obj i
  have le : i ≤ k := by simp only [k,evenIndex]; omega
  obtain ⟨r,hr⟩ := (evenComparisonTheorem E j).1 i
  have even : tailStart j + k = 2*r := by change tailStart j + k = r+r at hr; omega
  have aux (s n : ℕ) (e : s = 2*r)
      (z : HomotopyGroup.Pi (n+2) (E.obj.stage s) (E.obj.stage s).point) :
      ∃ K : Set P.X, IsCompact K ∧
        z ∈ Set.range (piMap ((M.map (includeSet P K)).hom.level s) n) := by
    subst s
    exact compactEven M P r n z
  obtain ⟨K,hK,w,hw⟩ := aux _ (excessDegree j + k) even (D.map (homOfLE le) v)
  let F := stablePiDiagram (M.obj (onSet P K)).E.obj j
  refine ⟨K,hK,colimit.ι F k (Additive.ofMul w),?_⟩
  unfold stablePiMap
  have e : (stablePiNatTrans (M.map (includeSet P K)).hom j).app k (Additive.ofMul w) =
      D.map (homOfLE le) v := congrArg Additive.ofMul hw
  exact (ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans (M.map (includeSet P K)).hom j) k)
    (Additive.ofMul w)).trans ((congrArg (fun z : D.obj k => colimit.ι D k z) e).trans
      (ConcreteCategory.congr_hom (colimit.w D (homOfLE le)) v))


open StableModel.Cubes

private theorem advanceNull {E : Spectrum.{0}} {n d : ℕ}
    (a : CubicalLoop d (E.stage n)) (hd : 2 ≤ d)
    (h : GenLoop.Homotopic a GenLoop.const) :
    GenLoop.Homotopic (advance E n a) GenLoop.const := by
  obtain ⟨j,m,rfl,rfl⟩ := tail n d hd
  have h0 : cl (E := E) (j := j) (m := m) a = 0 := Quotient.sound h
  have h1 := clNext (E := E) (j := j) (m := m) a
  rw [h0,map_zero] at h1
  exact Quotient.exact h1.symm

/-- The lifting and nullhomotopy tests can both start at even levels.
The number of subsequent suspensions can depend on the individual cube. -/
theorem stableOfEvenCubes {E F : Spectrum.{0}} (p : E ⟶ F)
    (sur : ∀ r d (a : CubicalLoop d (F.stage (2*r))), 2 ≤ d →
      Later F (Hits p) a)
    (inj : ∀ r d (a : CubicalLoop d (E.stage (2*r))), 2 ≤ d →
      GenLoop.Homotopic (mapLoop (p.level (2*r)) a) GenLoop.const →
      Later E (Null E) a) : stableEquivalence p := by
  have s (n : ℕ) (he : Even n) (d : ℕ) (a : CubicalLoop d (F.stage n))
      (hd : 2 ≤ d) : Later F (Hits p) a := by
    obtain ⟨r,hr⟩ := he
    rw [← two_mul] at hr
    subst n
    exact sur r d a hd
  have i (n : ℕ) (he : Even n) (d : ℕ) (a : CubicalLoop d (E.stage n))
      (hd : 2 ≤ d) (h : GenLoop.Homotopic (mapLoop (p.level n) a) GenLoop.const) :
      Later E (Null E) a := by
    obtain ⟨r,hr⟩ := he
    rw [← two_mul] at hr
    subst n
    exact inj r d a hd h
  apply stableOfLater
  · intro n d a hd
    by_cases e : Even n
    · exact s n e d a hd
    exact .step (s (n+1) (by simp only [Nat.even_iff] at e ⊢; omega) _ _ (by omega))
  · intro n d a hd h
    by_cases e : Even n
    · exact i n e d a hd h
    have hh := advanceNull _ hd h
    rw [advanceMap] at hh
    exact .step (i (n+1) (by simp only [Nat.even_iff] at e ⊢; omega) _ _ (by omega) hh)


open JointTopology.Homotopy P202.Topology

abbrev Paths (u : ThomFunctorSpec.Over P Q) :=
  {z : P.X × C(I,Q.X) // z.2 0 = u.g z.1}

def ev (u : ThomFunctorSpec.Over P Q) : C(I × Paths u,Q.X) :=
  ⟨fun z => z.2.val.2 z.1,continuous_snd.subtype_val.snd.eval continuous_fst⟩

def pathBase (u : ThomFunctorSpec.Over P Q) (t : I) : Base B :=
  ⟨Paths u,Q.f.comp ((ev u).comp (sectionAt _ t))⟩

def pathEnd (u : ThomFunctorSpec.Over P Q) : ThomFunctorSpec.Over (pathBase u 1) Q :=
  ⟨(ev u).comp (sectionAt _ 1),fun _ => rfl⟩

def constantPath (u : ThomFunctorSpec.Over P Q) (t : I) :
    ThomFunctorSpec.Over P (pathBase u t) :=
  ⟨⟨fun x => ⟨(x,.const _ (u.g x)),rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_of_continuous_uncurry (fun x : P.X => ContinuousMap.const I (u.g x))
      (u.g.continuous.comp continuous_fst))).subtype_mk _⟩,u.over⟩

def pathSource (u : ThomFunctorSpec.Over P Q) : ThomFunctorSpec.Over (pathBase u 0) P :=
  ⟨⟨fun z => z.val.1,continuous_subtype_val.fst⟩,
    fun z => (u.over z.val.1).symm.trans (congrArg Q.f z.property.symm)⟩

def grow (u : ThomFunctorSpec.Over P Q) :
    ((pathSource u).thenMap (constantPath u 0)).g.Homotopy (.id _) where
  toFun z := ⟨(z.2.val.1,⟨fun t => z.2.val.2 (z.1*t),by fun_prop⟩),
    by change z.2.val.2 (z.1 * 0) = _; rw [mul_zero]; exact z.2.property⟩
  continuous_toFun := by
    refine (continuous_snd.subtype_val.fst.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)).subtype_mk _
    exact continuous_fst.snd.subtype_val.snd.eval (continuous_fst.fst.mul continuous_snd)
  map_zero_left z := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by
    change z.val.2 (0*t) = u.g z.val.1
    rw [zero_mul,z.property]))
  map_one_left z := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by
    change z.val.2 (1*t) = z.val.2 t
    rw [one_mul]))

theorem pathEndWeak (u : ThomFunctorSpec.Over P Q) (hu : HPi.Spec.weakEquivalence u.g) :
    HPi.Spec.weakEquivalence (pathEnd u).g := by
  have hs : HPi.Spec.weakEquivalence (pathSource u).g :=
    weakHomotopyEquivalence_of_deformation _ (constantPath u 0).g (fun _ => rfl) (grow u).symm
  let H : (u.g.comp (pathSource u).g).Homotopy (pathEnd u).g :=
    ⟨ev u,fun z => z.property,fun _ => rfl⟩
  exact weakHomotopyEquivalence_of_homotopic ⟨H⟩
    (weakHomotopyEquivalence_comp _ _ hs hu)

def pathCylinder (u : ThomFunctorSpec.Over P Q) : Base B :=
  ⟨I × Paths u,Q.f.comp (ev u)⟩

def pathSection (u : ThomFunctorSpec.Over P Q) (t : I) :
    ThomFunctorSpec.Over (pathBase u t) (pathCylinder u) :=
  ⟨sectionAt _ t,fun _ => rfl⟩

theorem pathReduction (M : Realization B) (u : ThomFunctorSpec.Over P Q)
    (hs : ∀ t, IsIso (M.arrow (pathSection u t)))
    (he : IsIso (M.arrow (pathEnd u))) : IsIso (M.arrow u) := by
  have hj := overEquivalence M (constantPath u 0) (pathSource u)
    (ContinuousMap.Homotopy.refl _) (grow u) (fun _ _ => rfl)
    (fun t z => congrArg Q.f (congrArg z.val.2 (mul_zero t)))
  let k (t : I) := (constantPath u t).thenMap (pathSection u t)
  have eq : M.arrow (k 0) = M.arrow (k 1) := by
    let H : (k 0).g.Homotopy (k 1).g :=
      ⟨⟨fun z => (z.1,(constantPath u 0).g z.2),continuous_fst.prodMk
        ((constantPath u 0).g.continuous.comp continuous_snd)⟩,fun _ => rfl,fun _ => rfl⟩
    exact overHomotopy M H (fun _ x => u.over x)
  have comp (t : I) : M.arrow (k t) = M.arrow (constantPath u t) ≫ M.arrow (pathSection u t) := by
    unfold Realization.arrow k
    rw [M.compose,L.map_comp]
  have hi : IsIso (M.arrow (constantPath u 1) ≫ M.arrow (pathSection u 1)) := by
    rw [← comp,← eq,comp]
    infer_instance
  have hj' := IsIso.of_isIso_comp_right (M.arrow (constantPath u 1)) (M.arrow (pathSection u 1))
  have e : (constantPath u 1).thenMap (pathEnd u) = u := overExt (fun _ => rfl)
  have a : M.arrow u = M.arrow (constantPath u 1) ≫ M.arrow (pathEnd u) := by
    unfold Realization.arrow
    rw [← L.map_comp,← M.compose,e]
  rw [a]
  infer_instance


open JointTopology.Homotopy.HCG P202.Cellular
open private endpointWeak diskLift contPath contRun from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEquivLift

/-- Relative disk lifting for the ordinary mapping path projection.
Only the auxiliary lifting problem is formed in generated spaces. -/
theorem pathDisk (u : ThomFunctorSpec.Over P Q) (hu : HPi.Spec.weakEquivalence u.g)
    (n : ℕ) (b : C(P202.Cellular.Disk n,Q.X)) (a : C(P202.Cellular.Sphere n,Paths u))
    (ha : ∀ s, (pathEnd u).g (a s) = b (boundaryInclusion n s)) :
    ∃ l : C(P202.Cellular.Disk n,Paths u), (∀ x, (pathEnd u).g (l x) = b x) ∧
      ∀ s, l (boundaryInclusion n s) = a s := by
  obtain ⟨cP,wP⟩ := HCGMaps.weak P.X
  obtain ⟨cQ,wQ⟩ := HCGMaps.weak Q.X
  let m : C(K P.X,K Q.X) := ⟨_,HCGMaps.liftContinuous (u.g.continuous.comp cP)⟩
  have wm : HPi.Spec.weakEquivalence m :=
    weakHomotopyEquivalence_of_comp m ⟨_,cQ⟩ wQ
      (weakHomotopyEquivalence_comp ⟨_,cP⟩ u.g wP hu)
  let B' : C(P202.Cellular.Disk n,K Q.X) := ⟨_,HCGMaps.liftContinuous b.continuous⟩
  let f : P202.Cellular.Sphere n → HReplacements.mappingPath m := fun s =>
    forgetK.symm ⟨(forgetK.symm (a s).val.1,forgetK.symm
      ⟨fun t => forgetK.symm ((a s).val.2 t),HCGMaps.liftContinuous (a s).val.2.continuous⟩),
        congrArg forgetK.symm (a s).property⟩
  have cf : Continuous f := contPath (p := m) f
    (HCGMaps.liftContinuous a.continuous.subtype_val.fst)
    (HCGMaps.liftContinuous ((a.continuous.subtype_val.snd.comp continuous_fst).eval continuous_snd))
  obtain ⟨_,hc,hp⟩ := HPathFib.endpoint m
  obtain ⟨l,hl,hs⟩ := diskLift ⟨_,hc⟩ hp (endpointWeak m wm) n B' ⟨f,cf⟩
    (fun s => congrArg (forgetK (X := Q.X)).symm (ha s))
  let g : HReplacements.mappingPath m → Paths u := fun z =>
    ⟨(forgetK (forgetK z).val.1,⟨fun t => forgetK ((forgetK (forgetK z).val.2) t),
      cQ.comp (forgetK (forgetK z).val.2).continuous⟩),congrArg (forgetK (X := Q.X)) (forgetK z).property⟩
  have cg : Continuous g := ((cP.comp (HReplacements.continuous_pathSource m)).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun z => (g z).val.2) (cQ.comp (contRun m)))).subtype_mk _
  exact ⟨⟨g ∘ l,cg.comp l.continuous⟩,fun x => congrArg (forgetK (X := Q.X)) (hl x),
    fun s => congrArg g (hs s)⟩

/-- Reduction to interval transport and maps with the relative disk
lifting property. Neither test requires a CW structure on the base. -/
theorem invarianceOfCylinderAndDisk (M : Realization B)
    (cyl : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      (f : C(I × X,B.Space)) (t : I),
      IsIso (M.arrow (P := ⟨X,f.comp (sectionAt X t)⟩) (Q := ⟨I × X,f⟩)
        ⟨sectionAt X t,fun _ => rfl⟩))
    (disk : ∀ {Y Z : Base B} (p : ThomFunctorSpec.Over Y Z),
      (∀ n (b : C(P202.Cellular.Disk n,Z.X)) (a : C(P202.Cellular.Sphere n,Y.X)),
        (∀ s, p.g (a s) = b (boundaryInclusion n s)) →
        ∃ l : C(P202.Cellular.Disk n,Y.X), (∀ x, p.g (l x) = b x) ∧
          ∀ s, l (boundaryInclusion n s) = a s) → IsIso (M.arrow p)) :
    M.Invariance := by
  intro P Q u hu
  exact pathReduction M u (cyl (Paths u) (Q.f.comp (ev u)))
    (disk (pathEnd u) (pathDisk u hu))

end IndexGeometry.TOP05.ThomWeak

namespace IndexGeometry.TOP05.ThomWeak
open ThomFunctorSpec BottSpaceSpec ThomLevels ThomFunctor
open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open Set
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {B : BU} {P Q : Base B} {A : Utower} {r : ℕ}

def cutMap (A : Utower) (r : ℕ) := (universalCut A r).choose

lemma cutPt (A : Utower) (r : ℕ) (t : I) :
    cutMap A r (t,A.pt r) = A.pt r := (universalCut A r).choose_spec.1 t

lemma cutSupports (P : Base B) (A : Utower) (r : ℕ) (t : I) (x : P.X)
    (y : A.level r) (h : Supports P A r x y) : Supports P A r x (cutMap A r (t,y)) := by
  rcases h with e|⟨N,a,v,hx,e⟩
  · exact .inl (by rw [e,cutPt])
  rw [e,cutMap,(universalCut A r).choose_spec.2,act]
  split
  · exact .inr ⟨N,a,_,hx,rfl⟩
  · exact .inl rfl

def radial (P : Base B) (A : Utower) (r : ℕ) : C(I × level P A r,level P A r) :=
  (liftLevel (P := P) (Q := P) .snd (cutMap A r) (cutPt A r) (cutSupports P A r)).choose

lemma radialPt (P : Base B) (A : Utower) (r : ℕ) (t : I) :
    radial P A r (t,(level P A r).point) = (level P A r).point :=
  (liftLevel (P := P) (Q := P) .snd (cutMap A r) (cutPt A r) (cutSupports P A r)).choose_spec.1 t

lemma radialMk (t : I) (x : P.X) (y : A.level r) (h : Supports P A r x y) :
    radial P A r (t,mk P A r x y h) =
      mk P A r x (cutMap A r (t,y)) (cutSupports P A r t x y h) :=
  (liftLevel (P := P) (Q := P) .snd (cutMap A r) (cutPt A r) (cutSupports P A r)).choose_spec.2 t x y h

lemma radialZero (z : level P A r) : radial P A r (0,z) = z := by
  rcases levelCases z with h|⟨x,y,k,rfl⟩
  · rw [h,radialPt]
  have e : cutMap A r (0,y) = y := by
    rcases ThomRing.level_cases A evaluationOnto y with h|⟨N,a,v,rfl⟩
    · rw [h,cutPt]
    rw [cutMap,(universalCut A r).choose_spec.2]
    simp [act,expand,scale]
  rw [radialMk]
  exact (show ∀ w h, w = y → mk P A r x w h = mk P A r x y k from
    fun _ _ h => by subst_vars; rfl) _ _ e

lemma radialGone (z : level P A r) (h : vector P A r z ∉ ball A r) :
    radial P A r (1,z) = (level P A r).point := by
  rcases levelCases z with e|⟨x,y,k,rfl⟩
  · rw [e,radialPt]
  change y ∉ ball A r at h
  rw [radialMk]
  apply q_pt (z := .inl ⟨(x,_),cutSupports P A r 1 x y k⟩)
  change cutMap A r (1,y) = A.pt r
  rcases ThomRing.level_cases A evaluationOnto y with e|⟨N,a,v,rfl⟩
  · rw [e,cutPt]
  have hv : ¬radius v ≤ 1 := fun l => h ⟨N,a,v,rfl,l⟩
  rw [cutMap,(universalCut A r).choose_spec.2,act,ite_eq_right]
  simpa using (not_lt.mpr (le_of_not_ge hv))

lemma sameVector {u : ThomFunctorSpec.Over P Q}
    {m : BasedMap (level P A r) (level Q A r)} (hm : Acts u m) (z : level P A r) :
    vector Q A r (m z) = vector P A r z := by
  rcases levelCases z with e|⟨x,y,k,rfl⟩
  · rw [e,m.point_eq,(vector P A r).point_eq,(vector Q A r).point_eq]
  obtain ⟨_,e⟩ := hm x y k
  rw [e]
  rfl

lemma uniqueParam {x x' : P.X} {y : A.level r} {h h'}
    (e : mk P A r x y h = mk P A r x' y h') (ne : y ≠ A.pt r) : x = x' := by
  rcases (eq_collapse (infinity P A r) (.inl ⟨(x,y),h⟩) (.inl ⟨(x',y),h'⟩)).mp e with k|k
  · exact congrArg (fun z => z.val.1) (Sum.inl.inj k)
  exact (ne k.1).elim

lemma parametersOn {X : Type} [TopologicalSpace X] [Nonempty P.X]
    {g : X → level P A r} {U : Set X} (cg : ContinuousOn g U)
    (hn : ∀ x ∈ U, vector P A r (g x) ≠ A.pt r) :
    ∃ b : X → P.X, ContinuousOn b U ∧ ∀ x ∈ U, ∃ h,
      g x = mk P A r (b x) (vector P A r (g x)) h := by
  let g' : C(U,level P A r) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cg⟩
  obtain ⟨b,hb⟩ := recoverParameter g' (by
    intro x e
    exact hn x x.property ((congrArg (vector P A r) e).trans (vector P A r).point_eq))
  let f := Function.extend (@Subtype.val X U) b (fun _ => Classical.arbitrary P.X)
  have eq (x : U) : f x = b x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr (b.continuous.congr fun x => (eq x).symm),?_⟩
  intro x hx
  obtain ⟨y,k,e⟩ := hb ⟨x,hx⟩
  have w : g x = mk P A r (b ⟨x,hx⟩) y k := e
  have hfx : f x = b ⟨x,hx⟩ := eq ⟨x,hx⟩
  rw [w,hfx]
  exact ⟨_,rfl⟩

lemma mkProbe {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : C(X,P.X)) (y : C(X,A.level r)) (h : ∀ z, Supports P A r (x z) (y z)) :
    Continuous (fun z => mk P A r (x z) (y z) (h z)) := by
  let a : X → Raw P A r := fun z => .inl ⟨(x z,y z),h z⟩
  have c : Continuous a := continuous_inl.comp ((x.continuous.prodMk y.continuous).subtype_mk h)
  have cq : Continuous (q P A r) := isQuotientMap_quot_mk.continuous
  exact cq.comp (intoK c)

lemma nonemptySource {u : ThomFunctorSpec.Over P Q} (hp : Mesh.DiskLift u.g) (z : Q.X) :
    Nonempty P.X := by
  have h (s : P202.Cellular.Sphere 0) : False := by
    have e := mem_sphere_zero_iff_norm.mp s.property
    rw [Subsingleton.elim s.val 0,norm_zero] at e
    exact zero_ne_one e
  let a : C(P202.Cellular.Sphere 0,P.X) := ⟨fun s => (h s).elim,
    continuous_iff_continuousAt.mpr fun s => (h s).elim⟩
  obtain ⟨l,_⟩ := hp 0 (.const _ z) a (fun s => (h s).elim)
  exact ⟨l ⟨0,by simp⟩⟩

lemma mkParamEq {x x' : P.X} {y : A.level r} {h h'} (e : x = x') :
    mk P A r x y h = mk P A r x' y h' := by subst x'; rfl

/-- A cubical probe and prescribed face lifts admit a common lift
after radial truncation, which is also applied to the prescribed lifts. -/
theorem liftTruncated {J : Type} [Fintype J] {u : ThomFunctorSpec.Over P Q}
    (hp : Mesh.DiskLift u.g) {m : BasedMap (level P A r) (level Q A r)} (hm : Acts u m)
    (g : C(J → I,level Q A r)) {F : Set (J → I)}
    (hf : ∀ G : Mesh.Grid, G.Whole F) {a : (J → I) → level P A r}
    (ca : ContinuousOn a F) (ha : ∀ z ∈ F, m (a z) = g z) :
    ∃ l : C(J → I,level P A r),
      (∀ z, m (l z) = radial Q A r (1,g z)) ∧
      (∀ z ∈ F, l z = radial P A r (1,a z)) ∧
      ∀ z, g z = (level Q A r).point → l z = (level P A r).point := by
  classical
  let v := (vector Q A r).hom.comp g
  let U := {z | v z ≠ A.pt r}
  let S := v ⁻¹' ball A r
  let := (A.U r).cw
  have ht : T2Space (A.level r) := inferInstanceAs (T2Space (A.U r).space)
  have hu : IsOpen U := isOpen_ne_fun v.continuous continuous_const
  have hs : IsCompact S := ((closedBall A r).preimage v.continuous).isCompact
  have su : S ⊆ U := by
    intro z hz he
    exact offBall A r (he ▸ (show v z ∈ ball A r from hz))
  have gone (z) (hz : z ∉ S) : radial Q A r (1,g z) = (level Q A r).point :=
    radialGone _ hz
  have gone' (z) (hz : z ∉ S) (e : z ∈ F) : radial P A r (1,a z) = (level P A r).point := by
    apply radialGone
    rw [← sameVector hm,ha _ e]
    exact hz
  by_cases un : U.Nonempty
  · obtain ⟨z,hz⟩ := un
    have : Nonempty Q.X := by
      rcases levelCases (g z) with e|⟨x,_⟩
      · exact (hz ((congrArg (vector Q A r) e).trans (vector Q A r).point_eq)).elim
      exact ⟨x⟩
    have : Nonempty P.X := nonemptySource hp (Classical.arbitrary Q.X)
    obtain ⟨W,hw,sw,ku⟩ := hs.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr su)
    let K := closure W
    have ck : IsClosed K := isClosed_closure
    have : CompactSpace K := isCompact_iff_compactSpace.mp ck.isCompact
    obtain ⟨b,cb,eb⟩ := parametersOn (P := Q) (A := A) (r := r) (g := g)
      (U := U) g.continuous.continuousOn (fun _ h => h)
    obtain ⟨d,cd,ed⟩ := parametersOn (P := P) (A := A) (r := r) (g := a)
      (U := U ∩ F) (ca.mono inter_subset_right) (fun t h => by
        rw [← sameVector hm,ha _ h.2]; exact h.1)
    have reprA (t) (h : t ∈ U ∩ F) : ∃ j, a t = mk P A r (d t) (v t) j := by
      have ev : vector P A r (a t) = v t := (sameVector hm _).symm.trans
        (congrArg (vector Q A r) (ha t h.2))
      rw [← ev]
      exact ed t h
    have agree (t) (h : t ∈ U ∩ F) : u.g (d t) = b t := by
      obtain ⟨j,ej⟩ := reprA t h
      obtain ⟨j',ej'⟩ := eb t h.1
      obtain ⟨k,ek⟩ := hm (d t) (v t) j
      exact uniqueParam (ek.symm.trans ((congrArg m ej.symm).trans
        ((ha t h.2).trans ej'))) h.1
    obtain ⟨w,cw,ew,aw⟩ := Mesh.liftCompact hp ck.isCompact hu ku hf cb cd agree
    have repr (t) (h : t ∈ K) : ∃ k, g t = mk Q A r (u.g (w t)) (v t) k := by
      rw [ew t h]
      exact eb _ (ku h)
    choose k ek using repr
    let l (t : K) := radial P A r (1,mk P A r (w t) (v t)
      ((supports_iff u _ _).mp (k t t.property)))
    have cl : Continuous l :=
      (radial P A r).continuous.comp (continuous_const.prodMk
        (mkProbe (P := P) (A := A) (r := r) ⟨_,continuousOn_iff_continuous_domRestrict.mp cw⟩
          (v.comp ⟨Subtype.val,continuous_subtype_val⟩)
          (fun t : K => (supports_iff u _ _).mp (k t t.property))))
    let L (t : J → I) := if h : t ∈ K then l ⟨t,h⟩ else (level P A r).point
    have inside (t) (h : t ∈ K) : L t = l ⟨t,h⟩ := dite_eq_left h
    have outside (t) (h : t ∉ W) : L t = (level P A r).point := by
      unfold L
      split
      · apply radialGone
        exact fun s => h (sw s)
      · rfl
    have cL : Continuous L := by
      rw [← continuousOn_univ,show (univ : Set (J → I)) = K ∪ Wᶜ from
        (eq_univ_of_forall fun t => or_iff_not_imp_right.mpr fun h =>
          subset_closure (not_not.mp h)).symm]
      exact ((continuousOn_iff_continuous_domRestrict (f := L)).mpr (cl.congr fun t => (inside t t.property).symm)
        ).union_of_isClosed (continuousOn_const.congr outside) ck hw.isClosed_compl
    refine ⟨⟨L,cL⟩,?_,?_,?_⟩
    · intro t
      change m (L t) = _
      by_cases h : t ∈ K
      · rw [inside t h,ek t h,radialMk]
        unfold l
        rw [radialMk]
        exact (hm _ _ _).choose_spec
      have no : t ∉ W := fun e => h (subset_closure e)
      rw [outside _ no,m.point_eq,gone _ (fun e => no (sw e))]
    · intro t ht
      change L t = _
      by_cases h : t ∈ K
      · rw [inside t h]
        apply congrArg (fun z => radial P A r (1,z))
        obtain ⟨j,ej⟩ := reprA t ⟨ku h,ht⟩
        exact (mkParamEq (h' := j) (aw _ ⟨h,ht⟩)).trans ej.symm
      have no : t ∉ W := fun e => h (subset_closure e)
      exact (outside _ no).trans (gone' t (fun e => no (sw e)) ht).symm
    · intro t e
      exact outside t fun h => ku (subset_closure h)
        ((congrArg (vector Q A r) e).trans (vector Q A r).point_eq)
  · have no (t) : t ∉ S := fun h => un ⟨t,su h⟩
    exact ⟨.const _ _,fun t => m.point_eq.trans (gone t (no t)).symm,
      fun t h => (gone' t (no t) h).symm,fun _ _ => rfl⟩


variable {u : ThomFunctorSpec.Over P Q}
  {m : BasedMap (level P A r) (level Q A r)} {d : ℕ}

def endCut (P : Base B) (A : Utower) (r : ℕ) : BasedMap (level P A r) (level P A r) :=
  ⟨⟨fun z => radial P A r (1,z),(radial P A r).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,radialPt _ _ _ _⟩

lemma cutLoop (p : CubicalLoop d (level P A r)) :
    GenLoop.Homotopic p (mapLoop (endCut P A r) p) := by
  refine ⟨{ toFun := fun z => radial P A r (z.1,p z.2)
            continuous_toFun := (radial P A r).continuous.comp
              (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
            map_zero_left := fun _ => radialZero _
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  intro t v hv
  change radial P A r (t,p v) = p v
  rw [GenLoop.boundary p v hv,radialPt]

theorem liftLoop (hp : Mesh.DiskLift u.g) (hm : Acts u m)
    (q : CubicalLoop d (level Q A r)) :
    ∃ p : CubicalLoop d (level P A r), GenLoop.Homotopic (mapLoop m p) q := by
  obtain ⟨l,hl,_,pt⟩ := liftTruncated hp hm q.val (F := ∅)
    (a := fun _ => (level P A r).point) (fun _ _ h => h.elim)
    continuousOn_const (fun _ h => h.elim)
  let p : CubicalLoop d (level P A r) := ⟨l,fun v h => pt v (q.property v h)⟩
  have e : mapLoop m p = mapLoop (endCut Q A r) q := GenLoop.ext _ _ hl
  exact ⟨p,e.symm ▸ (cutLoop q).symm⟩

open P202.Topology.DiskCylinder

theorem reflectLoop (hp : Mesh.DiskLift u.g) (hm : Acts u m)
    (p q : CubicalLoop d (level P A r))
    (h : GenLoop.Homotopic (mapLoop m p) (mapLoop m q)) :
    GenLoop.Homotopic p q := by
  obtain ⟨H⟩ := h
  let e : (Fin (d+1) → I) ≃ₜ I × (Fin d → I) :=
    (cubeSucc d).trans (Homeomorph.prodComm _ _)
  let g : C(Fin (d+1) → I,level Q A r) := H.toContinuousMap.comp ⟨e,e.continuous⟩
  let F₀ := {z | (e z).1 = 0}
  let F₁ := {z | (e z).1 = 1}
  let a (z : Fin (d+1) → I) := if (e z).1 = 0 then p (e z).2 else q (e z).2
  have a₀ (z) (hz : z ∈ F₀) : a z = p (e z).2 := ite_eq_left hz
  have a₁ (z) (hz : z ∈ F₁) : a z = q (e z).2 :=
    ite_eq_right (show (e z).1 ≠ 0 from fun l => zero_ne_one (l.symm.trans hz))
  have ca : ContinuousOn a (F₀ ∪ F₁) :=
    ((p.val.continuous.comp e.continuous.snd).continuousOn.congr a₀).union_of_isClosed
      ((q.val.continuous.comp e.continuous.snd).continuousOn.congr a₁)
      (isClosed_eq e.continuous.fst continuous_const)
      (isClosed_eq e.continuous.fst continuous_const)
  have ha : ∀ z ∈ F₀ ∪ F₁, m (a z) = g z := by
    intro z hz
    change m (a z) = H ((e z).1,(e z).2)
    rcases hz with h|h
    · rw [a₀ _ h,show (e z).1 = 0 from h,H.apply_zero]
      rfl
    · rw [a₁ _ h,show (e z).1 = 1 from h,H.apply_one]
      rfl
  have whole (G : Mesh.Grid) : G.Whole (F₀ ∪ F₁) := by
    rintro z (h|h) w hw
    · change z 0 = 0 at h
      exact Or.inl ((G.fixed hw (i := 0) (h.symm ▸ G.zero)).trans h)
    · change z 0 = 1 at h
      exact Or.inr ((G.fixed hw (i := 0) (h.symm ▸ G.one)).trans h)
  obtain ⟨l,_,hl,pt⟩ := liftTruncated hp hm g whole ca ha
  refine (cutLoop p).trans (GenLoop.Homotopic.trans ?_ (cutLoop q).symm)
  refine ⟨{ toFun := fun z => l (e.symm z)
            continuous_toFun := l.continuous.comp e.symm.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro v
    have h0 : e.symm (0,v) ∈ F₀ := show (e (e.symm (0,v))).1 = 0 by simp
    rw [hl _ (Or.inl h0),a₀ _ h0,e.apply_symm_apply]
    rfl
  · intro v
    have h1 : e.symm (1,v) ∈ F₁ := show (e (e.symm (1,v))).1 = 1 by simp
    rw [hl _ (Or.inr h1),a₁ _ h1,e.apply_symm_apply]
    rfl
  · intro t v hv
    have z : g (e.symm (t,v)) = (level Q A r).point := by
      change H (e (e.symm (t,v))) = _
      rw [e.apply_symm_apply]
      exact (H.eq_fst t hv).trans ((mapLoop m p).property v hv)
    exact (pt _ z).trans ((mapLoop (endCut P A r) p).property v hv).symm

theorem diskPi (hp : Mesh.DiskLift u.g) (hm : Acts u m) (n : ℕ) :
    Function.Bijective (piMap m n) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun p q e => ?_
    exact Quotient.sound (reflectLoop hp hm p q (Quotient.exact e))
  · intro x
    refine Quotient.inductionOn x fun q => ?_
    obtain ⟨p,h⟩ := liftLoop hp hm q
    exact ⟨Quotient.mk' p,Quotient.sound h⟩

private lemma isoPiCongr {U V U' V' : BasedSpace.{0}}
    {f : BasedMap U V} {g : BasedMap U' V'} (a : U = U') (b : V = V')
    (h : HEq f g) (n : ℕ) (hg : Function.Bijective (piMap g n)) :
    Function.Bijective (piMap f n) := by
  subst U V
  cases h
  exact hg

theorem diskInverts (M : Realization B) (u : ThomFunctorSpec.Over P Q)
    (hp : Mesh.DiskLift u.g) : IsIso (M.arrow u) := by
  apply convenientStableEquivalence.Q_inverts
  apply Ambient.evenStable
  intro r n
  obtain ⟨m,he,_,hm⟩ := M.formula u r
  exact isoPiCongr ((M.obj P).stages r).1 ((M.obj Q).stages r).1 he n (diskPi hp hm n)

theorem invarianceOfCylinder (M : Realization B)
    (cyl : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      (f : C(I × X,B.Space)) (t : I),
      IsIso (M.arrow (P := ⟨X,f.comp (sectionAt X t)⟩) (Q := ⟨I × X,f⟩)
        ⟨sectionAt X t,fun _ => rfl⟩)) :
    M.Invariance :=
  invarianceOfCylinderAndDisk M cyl (fun u hu => diskInverts M u hu)

end IndexGeometry.TOP05.ThomWeak
open Set
namespace IndexGeometry.TOP05.ThomWeak
open ThomFunctorSpec BottSpaceSpec ThomLevels ThomFunctor
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {B : BU} {P Q : Base B} {A : Utower} {r N : ℕ}

namespace Motion

variable {X : Type} [TopologicalSpace X]
abbrev FramesAt (L : C(X × I, Plane ℂ r ↑N)) :=
  {z : X × Frame ℂ r N // spanMap z.2 = L (z.1,0)}

structure Movement (L : C(X × I, Plane ℂ r ↑N)) where
  move : C(I × FramesAt L,Frame ℂ r N)
  proj : ∀ t a, spanMap (move (t,a)) = L (a.val.1,t)
  start : ∀ a, move (0,a) = a.val.2
  fixed : ∀ a, (∀ s t, L (a.val.1,s) = L (a.val.1,t)) → ∀ t, move (t,a) = a.val.2
  equiv : ∀ t a b, a.val.1 = b.val.1 → ∀ g, Grass.right a.val.2 g = b.val.2 →
    Grass.right (move (t,a)) g = move (t,b)

theorem motion (hr : 1 ≤ r) (L : C(X × I, Plane ℂ r ↑N)) : Nonempty (Movement L) := by
  obtain ⟨D,proj,act,num,_⟩ := (Charts.principal ℂ r hr).1 N
  obtain ⟨T⟩ := ((JointTopology.Covering.principal.{0,0} D num).1.1 L).1
  let a (z : FramesAt L) : JointTopology.Grid.Fiber D.proj (L (z.val.1,0)) :=
    ⟨z.val.2,by rw [proj]; exact z.property⟩
  let f (p : I × FramesAt L) := (T.move p.2.val.1 0 p.1 (a p.2)).val
  have c : Continuous f :=
    T.joint (fun z : I × FramesAt L => z.2.val.1) (fun _ => 0) Prod.fst
      (fun z => a z.2) continuous_snd.subtype_val.fst continuous_const continuous_fst
      continuous_snd.subtype_val.snd
  refine ⟨⟨⟨f,c⟩,?_,?_,?_,?_⟩⟩
  · intro t z
    refine (congrFun proj _).symm.trans ?_
    exact (T.move z.val.1 0 t (a z)).property
  · intro z
    exact congrArg Subtype.val (T.same _ _ (a z))
  · intro z h t
    exact T.stationary _ h _ _ _
  · rintro t ⟨⟨x,v⟩,hv⟩ ⟨⟨y,w⟩,hw⟩ h g e
    change x = y at h
    subst y
    have k := T.respects x 0 t g (a ⟨(x,v),hv⟩) (a ⟨(x,v),hv⟩)
    have eq : JointTopology.Grid.actOp D g (L (x,0)) (a ⟨(x,v),hv⟩)
        (a ⟨(x,v),hv⟩) = a ⟨(x,w),hw⟩ := Subtype.ext (by
      change D.action.act v g = w
      rw [act]; exact e)
    rw [eq] at k
    have h' := congrArg Subtype.val k.symm
    change D.action.act _ g = _ at h'
    rw [act] at h'
    exact h'

lemma repOther {M : ℕ} {a : Frame ℂ r N} {b : Frame ℂ r M}
    (hb : LinearMap.range a.eval = LinearMap.range b.eval) (v : Std ℂ r) :
    ∃ w, A.rep a v = A.rep b w := by
  obtain ⟨w,hw⟩ := (show a.eval v ∈ LinearMap.range b.eval by rw [← hb]; exact ⟨v,rfl⟩)
  refine ⟨w,?_⟩
  rw [← ThomRing.extend_rep A (Nat.le_add_right N M) a,
      ← ThomRing.extend_rep A (Nat.le_add_left M N) b]
  exact ThomRing.equalComplex hb hw.symm

lemma changeRep {a b a' b' : Frame ℂ r N} {v w : Std ℂ r}
    (hs : spanMap a = spanMap b) (hv : A.rep a v = A.rep b w)
    (hm : ∀ g, Grass.right a g = b → Grass.right a' g = b') :
    A.rep a' v = A.rep b' w := by
  obtain ⟨g,hg⟩ := Charts.same_span a b hs
  have e : a.eval v = b.eval w := congrArg (fun z => z.vector.val) (ThomRing.common A hv)
  rw [← hg] at e
  have ev : v = g.val w := a.inj e
  rw [← hm _ hg,ev]
  refine ThomRing.equalComplex (a := a') (b := Grass.right a' g) (v := g.val w) (w := w) ?_ rfl
  exact congrArg Plane.space (Charts.span_right a' g).symm

abbrev DataAt (L : C(X × I,Plane ℂ r ↑N)) :=
  FramesAt L × OnePoint (Std ℂ r)

lemma compactData [CompactSpace X] (hr : 1 ≤ r)
    (L : C(X × I,Plane ℂ r ↑N)) : CompactSpace (DataAt L) := by
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let : T2Space (Plane ℂ r ↑N) := (Charts.planesT2 ℂ r hr).1 N
  have c : Continuous (spanMap : Frame ℂ r N → Plane ℂ r ↑N) := continuous_coinduced_rng
  let : CompactSpace (FramesAt L) := isCompact_iff_compactSpace.mp
    (isClosed_eq (c.comp continuous_snd) (L.continuous.comp
      (continuous_fst.prodMk continuous_const))).isCompact
  infer_instance

variable (A : Utower) (d : C(P.X × I,P.X)) (h0 : ∀ x, d (x,0) = x)
    {L : C(P.X × I,Plane ℂ r ↑N)} (T : Movement L)
    (hl : ∀ x t, B.tower.inc r (extendPlane le_top (L (x,t))) = P.f (d (x,t)))

def vec (t : I) (z : DataAt L) : A.level r :=
  (A.U r).inc N (frameEval r N (T.move (t,z.1),z.2))

lemma vecInf (t : I) (a : FramesAt L) : vec A T t (a,∞) = A.pt r := A.basedInc r N

lemma vecSome (t : I) (a : FramesAt L) (v : Std ℂ r) :
    vec A T t (a,OnePoint.some v) = A.rep (T.move (t,a)) v := rfl

include hl in
lemma supported (t : I) (z : DataAt L) :
    Supports P A r (d (z.1.val.1,t)) (vec A T t z) := by
  rcases z with ⟨a,v⟩
  induction v using OnePoint.rec with
  | infty => exact Or.inl (vecInf _ _ _ _)
  | coe v =>
    exact Or.inr ⟨N,T.move (t,a),v,by rw [T.proj]; exact (hl _ _).symm,rfl⟩

def pack (t : I) (z : DataAt L) : level P A r :=
  mk P A r (d (z.1.val.1,t)) (vec A T t z) (supported A d T hl t z)

lemma packInf (t : I) (a : FramesAt L) :
    pack A d T hl t (a,∞) = (level P A r).point :=
  q_pt (z := .inl ⟨_,supported A d T hl t (a,∞)⟩) (vecInf _ _ _ _)

lemma contPack [CompactSpace P.X] (hr : 1 ≤ r) :
    Continuous (fun z : I × DataAt L => pack A d T hl z.1 z.2) := by
  let : CompactSpace (DataAt L) := compactData hr L
  let : T2Space (Frame ℂ r N) := frameHausdorff
  exact mkProbe (P := P) (A := A) (r := r)
    ⟨_,d.continuous.comp (continuous_snd.fst.subtype_val.fst.prodMk continuous_fst)⟩
    ⟨_,((A.U r).emb N).continuous.comp ((contEval A r N).comp
      ((T.move.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))⟩
    (fun z => supported A d T hl z.1 z.2)

include h0 in
lemma repAt (x : P.X) (y : A.level r) (h : Supports P A r x y) :
    ∃ z : DataAt L, z.1.val.1 = x ∧ pack A d T hl 0 z = mk P A r x y h := by
  rcases h with e|⟨M,b,v,hb,e⟩
  · obtain ⟨a,ha⟩ := Charts.span_surjective (L (x,0))
    exact ⟨_,rfl,(packInf A d T hl 0 ⟨(x,a),ha⟩).trans (q_pt (z := .inl ⟨(x,y),Or.inl e⟩) e).symm⟩
  obtain ⟨a,ha⟩ := Charts.span_surjective (L (x,0))
  let z' : FramesAt L := ⟨(x,a),ha⟩
  have he : extendPlane le_top (spanMap b) = extendPlane le_top (spanMap a) := by
    apply (B.tower.emb r).injective
    rw [ha,hl,h0,hb]
  obtain ⟨w,hw⟩ := repOther (A := A) (a := b) (b := a) (congrArg Plane.space he) v
  let p : DataAt L := (z',OnePoint.some w)
  have hp : vec A T 0 p = y := by
    unfold p; rw [vecSome,T.start, e,hw]
  refine ⟨p,rfl,?_⟩
  exact congrArg (ThomFunctor.q P A r) (congrArg inK (congrArg Sum.inl
    (Subtype.ext (Prod.ext (h0 x) hp))))

include h0 in
lemma onto [Nonempty P.X] : Function.Surjective (pack A d T hl 0) := by
  intro z
  have pt : ∃ a, pack A d T hl 0 a = (level P A r).point := by
    let x := Classical.arbitrary P.X
    obtain ⟨a,ha⟩ := Charts.span_surjective (L (x,0))
    exact ⟨_,packInf A d T hl 0 ⟨(x,a),ha⟩⟩
  rcases levelCases z with e|⟨x,y,h,rfl⟩
  · rw [e]; exact pt
  obtain ⟨z,_,e⟩ := repAt A d h0 T hl x y h
  exact ⟨z,e⟩

open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
include h0 in
lemma respects (t : I) (p q : DataAt L) (he : pack A d T hl 0 p = pack A d T hl 0 q) :
    pack A d T hl t p = pack A d T hl t q := by
  have hv : vec A T 0 p = vec A T 0 q := congrArg (vector P A r) he
  rcases p with ⟨a,v⟩
  rcases q with ⟨b,w⟩
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact (packInf A d T hl t a).trans (packInf A d T hl t b).symm
  · rw [vecInf,vecSome] at hv; exact (ThomRing.rep_ne _ _ _ hv.symm).elim
  · rw [vecSome,vecInf] at hv; exact (ThomRing.rep_ne _ _ _ hv).elim
  · rename_i v w
    have hx : a.val.1 = b.val.1 := by
      have hv' : vec A T 0 (a,OnePoint.some v) ≠ A.pt r := ThomRing.rep_ne _ _ _
      have eq : d (a.val.1,0) = d (b.val.1,0) := by
        unfold pack at he
        rcases (eq_collapse (infinity P A r)
          (.inl ⟨_,supported A d T hl 0 (a,OnePoint.some v)⟩)
          (.inl ⟨_,supported A d T hl 0 (b,OnePoint.some w)⟩)).mp he with e|e
        · exact congrArg (fun z => z.val.1) (Sum.inl.inj e)
        exact (hv' e.1).elim
      rw [h0,h0] at eq
      exact eq
    rw [vecSome,vecSome,T.start,T.start] at hv
    have hs : spanMap a.val.2 = spanMap b.val.2 := by rw [a.property,b.property,hx]
    have ev := changeRep hs hv (T.equiv t a b hx)
    exact congrArg (ThomFunctor.q P A r) (congrArg inK (congrArg Sum.inl
      (Subtype.ext (Prod.ext (congrArg (fun x => d (x,t)) hx) ev))))

lemma closedFromCompact {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : C(Z,level P A r)) : IsClosedMap f := by
  let := (levelCG P A r).1
  intro S hs
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  rw [← range_domRestrict]
  exact isClosed_range_of_weakHausdorff (levelCG P A r).2 (CompHaus.of S)
    (f.comp ⟨Subtype.val,continuous_subtype_val⟩)

include h0 in
theorem descend [CompactSpace P.X] [Nonempty P.X] (hr : 1 ≤ r) :
    ∃ H : C(I × level P A r,level P A r),
      (∀ t z, H (t,pack A d T hl 0 z) = pack A d T hl t z) ∧
      (∀ z, H (0,z) = z) ∧ (∀ t, H (t,(level P A r).point) = (level P A r).point) := by
  let : CompactSpace (DataAt L) := compactData hr L
  let : T2Space (Frame ℂ r N) := frameHausdorff
  let f : C(DataAt L,level P A r) := ⟨_,(contPack A d T hl hr).comp
    ((continuous_const (y := (0 : I))).prodMk continuous_id)⟩
  have s : Function.Surjective f := onto A d h0 T hl
  have q := (closedFromCompact A f).isQuotientMap f.continuous s
  let H (z : I × level P A r) := pack A d T hl z.1 (Function.surjInv s z.2)
  have e (t z) : H (t,pack A d T hl 0 z) = pack A d T hl t z :=
    respects A d h0 T hl t _ _ (Function.surjInv_eq s _)
  have c : Continuous H := q.continuous_lift_prod_right
    ((contPack A d T hl hr).congr (fun z => (e z.1 z.2).symm))
  refine ⟨⟨H,c⟩,e,fun _ => Function.surjInv_eq s _,?_⟩
  intro t
  let x := Classical.arbitrary P.X
  obtain ⟨a,ha⟩ := Charts.span_surjective (L (x,0))
  let w : FramesAt L := ⟨(x,a),ha⟩
  exact (congrArg (fun z => H (t,z)) (packInf A d T hl 0 w).symm).trans
    ((e _ _).trans (packInf A d T hl t w))

include h0 T hl in
theorem deform [CompactSpace P.X] [Nonempty P.X] (hr : 1 ≤ r)
    (u : ThomFunctorSpec.Over Q P)
    (endpt : ∀ x, d (x,1) ∈ range u.g)
    (fix : ∀ t x, d (u.g x,t) = u.g x)
    {m : BasedMap (level Q A r) (level P A r)} (hm : Acts u m) :
    ∃ H : C(I × level P A r,level P A r),
      (∀ z, H (0,z) = z) ∧ (∀ t z, H (t,m z) = m z) ∧
      ∀ z, H (1,z) ∈ range m := by
  obtain ⟨H,eq,e0,pt⟩ := descend A d h0 T hl hr
  refine ⟨H,e0,?_,?_⟩
  · intro t z
    rcases levelCases z with e|⟨x,y,h,rfl⟩
    · rw [e,m.point_eq,pt]
    obtain ⟨k,ek⟩ := hm x y h
    obtain ⟨p,hp,e⟩ := repAt A d h0 T hl _ _ k
    rw [ek,← e,eq]
    have he (s t) : L (p.1.val.1,s) = L (p.1.val.1,t) := by
      have hh : extendPlane le_top (L (p.1.val.1,s)) =
          extendPlane le_top (L (p.1.val.1,t)) := by
        apply (B.tower.emb r).injective
        rw [hl,hl,hp,fix,fix]
      have e := congrArg Plane.space hh
      exact (Plane.mk.injEq ..).mpr e
    have hv : vec A T t p = vec A T 0 p := by
      unfold vec
      rw [T.fixed p.1 he,T.start]
    have hx : d (p.1.val.1,t) = d (p.1.val.1,0) := by rw [hp,fix,fix]
    exact congrArg (ThomFunctor.q P A r) (congrArg inK (congrArg Sum.inl
      (Subtype.ext (Prod.ext hx hv))))
  · intro z
    obtain ⟨w,rfl⟩ := onto A d h0 T hl z
    rw [eq]
    obtain ⟨x,hx⟩ := endpt w.1.val.1
    have k := supported A d T hl 1 w
    rw [← hx] at k
    have l := (supports_iff u _ _).mp k
    exact ⟨mk Q A r x _ l,(hm x _ l).choose_spec.trans (mkParamEq hx)⟩

end Motion

theorem retractPi {U V : BasedSpace.{0}} {m : BasedMap U V}
    (hm : IsClosedEmbedding m) (H : C(I × V,V))
    (e0 : ∀ z, H (0,z) = z) (fix : ∀ t z, H (t,m z) = m z)
    (endpt : ∀ z, H (1,z) ∈ range m) (n : ℕ) : Function.Bijective (piMap m n) := by
  choose f hf using endpt
  have left (z) : f (m z) = z := hm.injective ((hf _).trans (fix 1 z))
  let g : BasedMap V U :=
    ⟨⟨f,hm.isEmbedding.continuous_iff.mpr ((H.continuous.comp
      (continuous_const.prodMk continuous_id)).congr (fun z => (hf z).symm))⟩,
      by change f V.point = _; rw [← m.point_eq,left]⟩
  constructor
  · have h : Function.LeftInverse (piMap g n) (piMap m n) := by
      intro x
      refine Quotient.inductionOn x fun p => Quotient.sound ?_
      have e : mapLoop g (mapLoop m p) = p := GenLoop.ext _ _ (fun v => left (p v))
      exact e.symm ▸ GenLoop.Homotopic.refl p
    exact h.injective
  · intro x
    refine Quotient.inductionOn x fun p => ⟨Quotient.mk' (mapLoop g p),Eq.symm (Quotient.sound ?_)⟩
    refine ⟨{ toFun := fun z => H (z.1,p z.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
              map_zero_left := fun _ => e0 _
              map_one_left := fun v => (hf (p v)).symm
              prop' := ?_ }⟩
    intro t v hv
    change H (t,p v) = p v
    rw [GenLoop.boundary p v hv,← m.point_eq,fix]

/-- Over a compact base, a strong deformation retraction gives
bijections at every sufficiently high even level. -/
theorem compactDeform [CompactSpace Q.X] [Nonempty Q.X] (A : Utower)
    (u : ThomFunctorSpec.Over P Q) (hu : IsClosedEmbedding u.g)
    (d : C(Q.X × I,Q.X)) (h0 : ∀ x, d (x,0) = x)
    (endpt : ∀ x, d (x,1) ∈ range u.g) (fix : ∀ t x, d (u.g x,t) = u.g x) :
    ∃ k, ∀ r ≥ k, ∀ m : BasedMap (level P A r) (level Q A r), Acts u m →
      ∀ n, Function.Bijective (piMap m n) := by
  obtain ⟨k,hk⟩ := compactLift Q (.id _)
  refine ⟨max k 1,?_⟩
  intro r hr m hm n
  obtain ⟨l,hl⟩ := hk r ((le_max_left _ _).trans hr)
  obtain ⟨N,g,hg⟩ := Grassmann.reduction.1 ℂ r Q.X l
  have hr' := (le_max_right _ _).trans hr
  obtain ⟨T⟩ := Motion.motion hr' (g.comp d)
  have he (x t) : B.tower.inc r (extendPlane le_top ((g.comp d) (x,t))) = Q.f (d (x,t)) :=
    (congrArg (B.tower.inc r) (hg _)).trans (hl _)
  obtain ⟨H,a,b,c⟩ := Motion.deform A d h0 T he hr' u endpt fix hm
  exact retractPi (closedLevel hu hm (closedQuotient Q A r)) H a b c n

open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs

lemma evenLater (E : ConvenientSpectrum.{0}) (j : ℤ) (i k : ℕ) :
    ∃ t r : ℕ, i ≤ t ∧ k ≤ r ∧ tailStart j + t = 2*r := by
  let t := (evenIndex j).obj (i+k)
  have he := (evenComparisonTheorem E j).1 (i+k)
  obtain ⟨r,hr⟩ := he
  refine ⟨t,r,?_⟩
  simp only [t,evenIndex] at *
  omega

lemma laterIso {E F : ConvenientSpectrum.{0}} (p : E ⟶ F)
    (k : ℕ) (h : ∀ r ≥ k, ∀ n, Function.Bijective (piMap (p.hom.level (2*r)) n)) :
    convenientStableEquivalence p := by
  intro j
  let D := stablePiDiagram E.obj j
  let G := stablePiDiagram F.obj j
  let f := stablePiNatTrans p.hom j
  have hi (i : ℕ) : ∃ t, i ≤ t ∧ Function.Bijective (f.app t) := by
    obtain ⟨t,r,le,hr,eq⟩ := evenLater E j i k
    refine ⟨t,le,?_⟩
    have e : Function.Bijective (piMap (p.hom.level (tailStart j+t)) (excessDegree j+t)) := by
      rw [eq]
      exact h r hr _
    exact e
  change IsIso (colimMap f)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i,v,rfl⟩ := Concrete.colimit_exists_rep D x
    rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply] at hx
    have eq : colimit.ι G i (f.app i v) = colimit.ι G i 0 := by rwa [map_zero]
    obtain ⟨l,s,t,hl⟩ := Concrete.colimit_exists_of_rep_eq G (f.app i v) 0 eq
    obtain ⟨n,le,hn⟩ := hi l
    have hz : D.map (s ≫ homOfLE le) v = 0 := by
      apply hn.1
      rw [← ConcreteCategory.comp_apply,f.naturality,ConcreteCategory.comp_apply,
        CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,hl,map_zero,map_zero,map_zero]
    rw [← colimit.w D (s ≫ homOfLE le),ConcreteCategory.comp_apply,hz,map_zero]
  · intro x
    obtain ⟨i,v,rfl⟩ := Concrete.colimit_exists_rep G x
    obtain ⟨t,le,ht⟩ := hi i
    obtain ⟨w,hw⟩ := ht.2 (G.map (homOfLE le) v)
    refine ⟨colimit.ι D t w,?_⟩
    rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply,hw,
      ← ConcreteCategory.comp_apply,colimit.w]

theorem compactRetract (M : Realization B) [CompactSpace Q.X] [Nonempty Q.X]
    (u : ThomFunctorSpec.Over P Q) (hu : IsClosedEmbedding u.g)
    (d : C(Q.X × I,Q.X)) (h0 : ∀ x, d (x,0) = x)
    (endpt : ∀ x, d (x,1) ∈ range u.g) (fix : ∀ t x, d (u.g x,t) = u.g x) :
    convenientStableEquivalence (M.map u) := by
  obtain ⟨k,hk⟩ := compactDeform M.A u hu d h0 endpt fix
  apply laterIso _ k
  intro r hr n
  obtain ⟨m,he,_,hm⟩ := M.formula u r
  exact isoPiCongr ((M.obj P).stages r).1 ((M.obj Q).stages r).1 he n (hk r hr m hm n)

/-- Each compact set of parameters is covered by a smaller comparison.
The two squares below need only commute on the bases. -/
def Captures (M : Realization B) (u : ThomFunctorSpec.Over P Q) : Prop :=
  ∀ K : Set Q.X, IsCompact K →
    ∃ (Y Z : Base B) (v : ThomFunctorSpec.Over Y Z)
      (a : ThomFunctorSpec.Over Y P) (b : ThomFunctorSpec.Over Z Q),
      IsClosedEmbedding a.g ∧ IsClosedEmbedding b.g ∧
      (∀ x, b.g (v.g x) = u.g (a.g x)) ∧ K ⊆ range b.g ∧
      u.g ⁻¹' K ⊆ range a.g ∧ convenientStableEquivalence (M.map v)

variable {u : ThomFunctorSpec.Over P Q}

lemma radialComm {m : BasedMap (level P A r) (level Q A r)} (hm : Acts u m)
    (x : level P A r) :
    m (radial P A r (1,x)) = radial Q A r (1,m x) := by
  rcases levelCases x with e|⟨x,y,k,rfl⟩
  · rw [e,radialPt,m.point_eq,radialPt]
  obtain ⟨j,ej⟩ := hm x y k
  rw [ej,radialMk,radialMk]
  exact (hm _ _ _).choose_spec

lemma radialIn {m : BasedMap (level P A r) (level Q A r)} (hm : Acts u m)
    (z : level Q A r)
    (h : ∀ x y k, z = mk Q A r x y k → y ∈ ball A r → x ∈ range u.g) :
    radial Q A r (1,z) ∈ range m := by
  by_cases s : vector Q A r z ∈ ball A r
  · rcases levelCases z with e|⟨x,y,k,rfl⟩
    · exact ⟨_,m.point_eq.trans (by rw [e,radialPt])⟩
    obtain ⟨p,rfl⟩ := h x y k rfl s
    let j := (supports_iff u _ _).mp k
    exact ⟨radial P A r (1,mk P A r p y j),(radialComm hm _).trans
      (congrArg (fun w => radial Q A r (1,w)) (hm p y j).choose_spec)⟩
  exact ⟨_,m.point_eq.trans (radialGone _ s).symm⟩

lemma captureNull {Y Z : Base B} {v : ThomFunctorSpec.Over Y Z}
    {a : ThomFunctorSpec.Over Y P} {b : ThomFunctorSpec.Over Z Q}
    {m : BasedMap (level P A r) (level Q A r)}
    {i : BasedMap (level Y A r) (level P A r)}
    {j : BasedMap (level Z A r) (level Q A r)}
    {f : BasedMap (level Y A r) (level Z A r)}
    (hm : Acts u m) (hi : Acts a i) (hj : Acts b j) (hf : Acts v f)
    (ai : IsClosedEmbedding a.g) (bj : IsClosedEmbedding b.g)
    (eq : ∀ x, b.g (v.g x) = u.g (a.g x))
    {d : ℕ} (p : CubicalLoop d (level P A r))
    (H : (mapLoop m p).val.HomotopyRel (GenLoop.const : CubicalLoop d (level Q A r)).val
      (Cube.boundary (Fin d)))
    (src : ∀ z, radial P A r (1,p z) ∈ range i)
    (tgt : ∀ z, radial Q A r (1,H z) ∈ range j) :
    ∃ q : CubicalLoop d (level Y A r),
      GenLoop.Homotopic (mapLoop i q) p ∧ GenLoop.Homotopic (mapLoop f q) GenLoop.const := by
  have ei := closedLevel ai hi (closedQuotient P A r)
  have ej := closedLevel bj hj (closedQuotient Q A r)
  choose l hl using src
  choose h hh using tgt
  have cl : Continuous l := ei.isEmbedding.continuous_iff.mpr
    (((radial P A r).continuous.comp (continuous_const.prodMk p.val.continuous)).congr
      fun z => (hl z).symm)
  have ch : Continuous h := ej.isEmbedding.continuous_iff.mpr
    (((radial Q A r).continuous.comp (continuous_const.prodMk H.continuous)).congr
      fun z => (hh z).symm)
  let q : CubicalLoop d (level Y A r) := ⟨⟨l,cl⟩,fun z hz =>
    ei.injective ((hl z).trans (by rw [GenLoop.boundary p z hz,radialPt,i.point_eq]))⟩
  have e : mapLoop i q = mapLoop (endCut P A r) p := GenLoop.ext _ _ hl
  refine ⟨q,e.symm ▸ (cutLoop p).symm,?_⟩
  have comm (x) : j (f x) = m (i x) := by
    rcases levelCases x with e'|⟨x,y,k,rfl⟩
    · rw [e',f.point_eq,j.point_eq,i.point_eq,m.point_eq]
    obtain ⟨_,h1⟩ := hf x y k
    obtain ⟨_,h2⟩ := hi x y k
    rw [h1,h2,(hj _ _ _).choose_spec,(hm _ _ _).choose_spec]
    exact mkParamEq (eq x)
  refine ⟨{ toFun := h
            continuous_toFun := ch
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    apply ej.injective
    change j (h (0,z)) = j (f (l z))
    rw [hh,comm,hl,radialComm hm,H.apply_zero]
    rfl
  · intro z
    apply ej.injective
    change j (h (1,z)) = j (level Z A r).point
    rw [hh,H.apply_one,j.point_eq]
    exact radialPt _ _ _ _
  · intro t z hz
    apply ej.injective
    change j (h (t,z)) = j ((mapLoop f q) z)
    rw [hh,H.eq_fst t hz]
    have hz' := (mapLoop m p).property z hz
    rw [hz',radialPt,GenLoop.boundary (mapLoop f q) z hz,j.point_eq]

abbrev PiAt (X : BasedSpace.{0}) (n : ℕ) := HomotopyGroup.Pi (n+2) X X.point

def FromKernel (M : Realization B) (P : Base B) (s n : ℕ) {X : BasedSpace.{0}}
    (x : PiAt X n) : Prop :=
  ∃ (Y Z : Base B) (v : ThomFunctorSpec.Over Y Z) (a : ThomFunctorSpec.Over Y P),
    convenientStableEquivalence (M.map v) ∧
    ∃ y : PiAt ((M.obj Y).E.obj.stage s) n,
      HEq (piMap ((M.map a).hom.level s) n y) x ∧
      piMap ((M.map v).hom.level s) n y = 1

lemma moveKernel {U V W U' V' W' : BasedSpace.{0}}
    {i : BasedMap U V} {f : BasedMap U W}
    {i' : BasedMap U' V'} {f' : BasedMap U' W'}
    (hu : U = U') (hv : V = V') (hw : W = W')
    (hi : HEq i i') (hf : HEq f f') (n : ℕ)
    (y : PiAt U' n) (h : piMap f' n y = 1) :
    ∃ z : PiAt U n, HEq (piMap i n z) (piMap i' n y) ∧ piMap f n z = 1 := by
  subst U V W
  cases hi
  cases hf
  exact ⟨y,HEq.rfl,h⟩

theorem levelKernel {M : Realization B} (hc : Captures M u)
    {m : BasedMap (level P M.A r) (level Q M.A r)} (hm : Acts u m)
    (n : ℕ) (x : PiAt (level P M.A r) n) (h : piMap m n x = 1) :
    FromKernel M P (2*r) n x := by
  revert h
  refine Quotient.inductionOn x fun p h => ?_
  have hh : GenLoop.Homotopic (mapLoop m p) GenLoop.const := Quotient.exact h
  obtain ⟨H⟩ := hh
  obtain ⟨K,hK,mem,_⟩ := compactParameters H.toContinuousMap (ball M.A r)
    (closedBall M.A r) (offBall M.A r)
  obtain ⟨Y,Z,v,a,b,ai,bj,eq,bk,ak,iso⟩ := hc K hK
  obtain ⟨i,ei,_,hi⟩ := M.formula a r
  obtain ⟨j,_,_,hj⟩ := M.formula b r
  obtain ⟨f,ef,_,hf⟩ := M.formula v r
  have s (z) : radial P M.A r (1,p z) ∈ range i := by
    apply radialIn (u := a) hi
    intro x y k e hy
    obtain ⟨l,el⟩ := hm x y k
    exact ak (mem (0,z) _ _ l ((H.apply_zero z).trans ((congrArg m e).trans el)) hy)
  have t (z) : radial Q M.A r (1,H z) ∈ range j :=
    radialIn (u := b) hj _ (fun x y k e hy => bk (mem z x y k e hy))
  obtain ⟨q,hq,hf'⟩ := captureNull hm hi hj hf ai bj eq p H s t
  have ex : piMap i n (Quotient.mk' q) = Quotient.mk' p := Quotient.sound hq
  have ey : piMap f n (Quotient.mk' q) = 1 := Quotient.sound hf'
  obtain ⟨z,hz,hz'⟩ := moveKernel ((M.obj Y).stages r).1 ((M.obj P).stages r).1
    ((M.obj Z).stages r).1 ei ef n _ ey
  exact ⟨Y,Z,v,a,iso,z,hz.trans (heq_of_eq ex),hz'⟩

lemma changeKernel (M : Realization B) (P : Base B) (s n : ℕ)
    {U V U' V' : BasedSpace.{0}} {m : BasedMap U V} {f : BasedMap U' V'}
    (hu : U = U') (hv : V = V') (he : HEq m f)
    (h : ∀ x : PiAt U' n, piMap f n x = 1 → FromKernel M P s n x) :
    ∀ x : PiAt U n, piMap m n x = 1 → FromKernel M P s n x := by
  subst U V
  cases he
  exact h

lemma stageKernel {M : Realization B} (hc : Captures M u) (s n : ℕ) (hs : Even s) :
    ∀ x : PiAt ((M.obj P).E.obj.stage s) n,
      piMap ((M.map u).hom.level s) n x = 1 → FromKernel M P s n x := by
  obtain ⟨r,hr⟩ := hs
  rw [← two_mul] at hr
  subst s
  obtain ⟨m,he,_,hm⟩ := M.formula u r
  exact changeKernel M P _ _ ((M.obj P).stages r).1 ((M.obj Q).stages r).1 he
    (levelKernel hc hm n)

lemma stableKernel {M : Realization B} (hc : Captures M u) (j : ℤ)
    (t : ℕ) (ht : Even (tailStart j + t))
    (x : (stablePiDiagram (M.obj P).E.obj j).obj t)
    (hx : (stablePiNatTrans (M.map u).hom j).app t x = 0) :
    colimit.ι (stablePiDiagram (M.obj P).E.obj j) t x = 0 := by
  obtain ⟨Y,Z,v,a,iso,y,hy,hz⟩ := stageKernel hc _ (excessDegree j+t) ht x hx
  let D := stablePiDiagram (M.obj Y).E.obj j
  let w : D.obj t := Additive.ofMul y
  have e : (stablePiNatTrans (M.map a).hom j).app t w = x := eq_of_heq hy
  have z : (stablePiNatTrans (M.map v).hom j).app t w = 0 := hz
  have h : colimit.ι D t w = 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective _).mp (iso j)).1
    change colimMap (stablePiNatTrans (M.map v).hom j) _ = colimMap (stablePiNatTrans (M.map v).hom j) _
    erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply,z,map_zero,map_zero]
  rw [← e]
  erw [← ConcreteCategory.comp_apply,← ι_colimMap,ConcreteCategory.comp_apply,h,map_zero]

lemma piCompose (M : Realization B) {R : Base B}
    (u : ThomFunctorSpec.Over P Q) (v : ThomFunctorSpec.Over Q R) (j : ℤ) :
    stablePiMap (M.map (u.thenMap v)).hom j =
      stablePiMap (M.map u).hom j ≫ stablePiMap (M.map v).hom j := by
  rw [M.compose]
  exact (stablePiFunctor j).map_comp (M.map u).hom (M.map v).hom

theorem captureSurj {M : Realization B} (hc : Captures M u) (j : ℤ) :
    Function.Surjective (stablePiMap (M.map u).hom j) := by
  intro x
  obtain ⟨K,hK,w,hw⟩ := compactStable M Q j x
  obtain ⟨Y,Z,v,a,b,_,bj,eq,bk,_,iso⟩ := hc K hK
  choose g hg using fun y : K => bk y.property
  have cg : Continuous g := bj.isEmbedding.continuous_iff.mpr
    (continuous_subtype_val.congr fun y => (hg y).symm)
  let c : ThomFunctorSpec.Over (onSet Q K) Z :=
    ⟨⟨g,cg⟩,fun y => (b.over (g y)).symm.trans (congrArg Q.f (hg y))⟩
  have e : c.thenMap b = includeSet Q K := overExt hg
  have e' : a.thenMap u = v.thenMap b := overExt fun y => (eq y).symm
  obtain ⟨z,hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (iso j)).2
    (stablePiMap (M.map c).hom j w)
  refine ⟨stablePiMap (M.map a).hom j z,?_⟩
  erw [← ConcreteCategory.comp_apply,← piCompose,e',piCompose,ConcreteCategory.comp_apply,hz,
    ← ConcreteCategory.comp_apply,← piCompose,e]
  exact hw

theorem capturedStable {M : Realization B} (hc : Captures M u) :
    convenientStableEquivalence (M.map u) := by
  intro j
  let D := stablePiDiagram (M.obj P).E.obj j
  let G := stablePiDiagram (M.obj Q).E.obj j
  let f := stablePiNatTrans (M.map u).hom j
  change IsIso (colimMap f)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,captureSurj hc j⟩
  intro x hx
  obtain ⟨i,w,rfl⟩ := Concrete.colimit_exists_rep D x
  rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply] at hx
  have eq : colimit.ι G i (f.app i w) = colimit.ι G i 0 := by rwa [map_zero]
  obtain ⟨l,s,t,hl⟩ := Concrete.colimit_exists_of_rep_eq G (f.app i w) 0 eq
  obtain ⟨n,r,le,_,hn⟩ := evenLater (M.obj P).E j l 0
  have hz : f.app n (D.map (s ≫ homOfLE le) w) = 0 := by
    rw [← ConcreteCategory.comp_apply,f.naturality,ConcreteCategory.comp_apply,
      CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,hl,map_zero,map_zero]
  rw [← colimit.w D (s ≫ homOfLE le),ConcreteCategory.comp_apply]
  exact stableKernel hc j n ⟨r,by omega⟩ _ hz

variable {X : Type} [TopologicalSpace X] [T2Space X]

abbrev cylinderBase (f : C(I × X,B.Space)) : Base B := ⟨I × X,f⟩
abbrev slice (f : C(I × X,B.Space)) (t : I) : Base B := ⟨X,f.comp (sectionAt X t)⟩
def sectionOver (f : C(I × X,B.Space)) (t : I) :
    ThomFunctorSpec.Over (slice f t) (cylinderBase f) := ⟨sectionAt X t,fun _ => rfl⟩

lemma compactSection (M : Realization B) [CompactSpace X] [Nonempty X]
    (f : C(I × X,B.Space)) (t : I) :
    convenientStableEquivalence (M.map (sectionOver f t)) := by
  let d : C((I × X) × I,I × X) :=
    ⟨fun z => (Set.Icc.convexComb z.1.1 t z.2,z.1.2),by
      unfold Set.Icc.convexComb
      fun_prop⟩
  have hu : IsClosedEmbedding (sectionOver f t).g :=
    (sectionAt X t).continuous.isClosedEmbedding (fun _ _ e => congrArg Prod.snd e)
  apply compactRetract M _ hu d
  · intro x
    exact Prod.ext (Set.Icc.convexComb_zero _ _) rfl
  · intro x
    exact ⟨x.2,Prod.ext (Set.Icc.convexComb_one _ _).symm rfl⟩
  · intro s x
    exact Prod.ext (Set.Icc.convexComb_eq t s) rfl

lemma sectionCaptured (M : Realization B) [Nonempty X] (f : C(I × X,B.Space)) (t : I) :
    Captures M (sectionOver f t) := by
  intro S hs
  let x := Classical.arbitrary X
  let K := insert x (Prod.snd '' S)
  have hk : IsCompact K := (hs.image continuous_snd).insert x
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Nonempty K := ⟨⟨x,mem_insert _ _⟩⟩
  let i : C(I × K,I × X) := ⟨Prod.map id Subtype.val,
    continuous_id.prodMap continuous_subtype_val⟩
  let g := f.comp i
  let a : ThomFunctorSpec.Over (slice g t) (slice f t) :=
    ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩
  let b : ThomFunctorSpec.Over (cylinderBase g) (cylinderBase f) := ⟨i,fun _ => rfl⟩
  have h := hk.isClosed.isClosedEmbedding_subtypeVal
  refine ⟨_,_,sectionOver g t,a,b,h,IsClosedEmbedding.id.prodMap h,fun _ => rfl,?_,?_,
    compactSection M g t⟩
  · intro z hz
    exact ⟨(z.1,⟨z.2,mem_insert_of_mem x ⟨z,hz,rfl⟩⟩),rfl⟩
  · intro y hy
    exact ⟨⟨y,mem_insert_of_mem x ⟨(t,y),hy,rfl⟩⟩,rfl⟩

theorem invariance : ThomWeakSpec.invariance := by
  intro B M
  apply invarianceOfCylinder M
  intro X top haus f t
  change IsIso (M.arrow (sectionOver f t))
  rcases isEmpty_or_nonempty X with h|h
  · let g : ThomFunctorSpec.Over (cylinderBase f) (slice f t) :=
      ⟨.snd,fun z => (h.false z.2).elim⟩
    have a : (sectionOver f t).thenMap g = .id _ := overExt (fun _ => rfl)
    have b : g.thenMap (sectionOver f t) = .id _ := overExt (fun z => (h.false z.2).elim)
    exact ⟨⟨M.arrow g,by unfold Realization.arrow; rw [← L.map_comp,← M.compose,a,M.identity,L.map_id]; rfl,
      by unfold Realization.arrow; rw [← L.map_comp,← M.compose,b,M.identity,L.map_id]; rfl⟩⟩
  exact convenientStableEquivalence.Q_inverts _ (capturedStable (sectionCaptured M f t))

end IndexGeometry.TOP05.ThomWeak

namespace IndexGeometry.TOP05.ThomWeak
open ThomFunctorSpec BottSpaceSpec ThomFunctor JointTopology.Homotopy
open TelescopeSpec (step)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- In the mapping telescope application P consists of finite telescopes,
R of the original terms, and k includes the last term. The comparison of
successive terms only needs to commute up to homotopy over BU. -/
theorem weakUnion : ThomWeakSpec.weakUnion := by
  intro B M inst P R Q W j s r k w comm closed cover final hk hw ht
  let down : TelescopeSpec.J.{0} ⥤ ℕ := (show Monotone (ULift.down : TelescopeSpec.J.{0} → ℕ) from fun _ _ h => h).functor
  let v : ∀ n : ℕ, (M.obj (P ⟨n⟩)).E ⟶ (M.obj (P ⟨n+1⟩)).E := fun n => M.map (s ⟨n⟩)
  let D := down ⋙ CategoryTheory.Functor.ofSequence v
  have ds (i : TelescopeSpec.J.{0}) : D.map (step i) = M.map (s i) :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ v i.down
  let c : Cocone D :=
    ⟨(M.obj Q).E,⟨fun i => M.map (j i),fun _ _ h => Telescope.natural (F := D)
      (G := (CategoryTheory.Functor.const _).obj (M.obj Q).E) (fun i => M.map (j i)) (by
        intro i
        change D.map (step i) ≫ M.map (j _) = M.map (j i) ≫ 𝟙 _
        erw [ds,← M.compose,Category.comp_id,overExt (u := (s i).thenMap (j _)) (v := j i) (comm i)]) h⟩⟩
  let m : ∀ n : ℕ, M.T (R ⟨n⟩) ⟶ M.T (R ⟨n+1⟩) := fun n => M.arrow (r ⟨n⟩)
  let F := down ⋙ CategoryTheory.Functor.ofSequence m
  have fs (i : TelescopeSpec.J.{0}) : F.map (step i) = M.arrow (r i) :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ m i.down
  have ik (i) := invariance M (k i) (hk i)
  have iw := invariance M w hw
  let a : ∀ i, F.obj i ≅ L.obj (D.obj i) := fun i => asIso (M.arrow (k i))
  have ha (i) : F.map (step i) ≫ (a _).hom = (a i).hom ≫ L.map (D.map (step i)) := by
    obtain ⟨h,o⟩ := ht i
    rw [fs,ds]
    have e := overHomotopy M (u := (r i).thenMap (k _)) (v := (k i).thenMap (s i)) h o
    rw [arrowThen,arrowThen] at e
    exact e
  obtain ⟨d,hd,t,eq⟩ := cylinderReduction M D c P Q j s (fun i => Iso.refl _) (Iso.refl _)
    (fun i => by rw [ds]; simp) (fun i => by simp [c]) comm closed cover final F a ha
  refine ⟨F,d,fun _ => Iso.refl _,t ≪≫ asIso (M.arrow w),hd,fun i => by rw [fs]; simp,?_⟩
  intro i
  rw [Iso.trans_hom,← Category.assoc,eq,arrowThen,arrowThen]
  simp only [Iso.refl_hom,Category.id_comp]
  erw [L.map_id,Category.comp_id]
  rfl

end IndexGeometry.TOP05.ThomWeak
