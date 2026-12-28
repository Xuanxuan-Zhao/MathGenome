import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import Mathlib.Topology.Covering.FundamentalGroupCircle
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BObEdges
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEdgeDifference
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObLoops

noncomputable section
namespace JointTopology.Bundles.Loop.Obstruction
open P202.Cellular P202Specs.SingularChains Top03Specs.LocalSingular Difference
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] [CWStructure X]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}
  {L : LocalSystems.integral.{0,u} X}

lemma delta_unique {b : Cells L 1} {v w : Cells L 2} (hv : Delta b v) (hw : Delta b w) :
    v = w := by
  funext c
  obtain ⟨⟨x,p,_,⟨d⟩⟩,formula⟩ := signed c
  have h := (formula L b v hv x p d _ (.refl _)).trans
    (formula L b w hw x p d _ (.refl _)).symm
  simpa only [back_id] using h

lemma values_unique {M : Coefficients inc} {s t : Section inc 1} {b b' : Cells M.L 1}
    (charts : Charts inc) (hb : EdgeValues M s t b) (hb' : EdgeValues M s t b') :
    b = b' := by
  funext e
  let T := (charts 1 (characteristic X 1 e)).some
  obtain ⟨_,_,h⟩ := hb e T
  obtain ⟨_,_,h'⟩ := hb' e T
  exact h.trans h'.symm

lemma correction (M : Coefficients inc) (charts : Charts inc) (H : Difference.result inc)
    (s : Section inc 1) (w : Cells M.L 2) (hw : ∀ c T, w c = value M s c T)
    (ext : ∀ t : Section inc 1, (∀ c T, value M t c T = 0) → extendsToTwo t)
    {b : Cells M.L 1} (hb : Delta b (-w)) :
    ∃ t, Agree s t ∧ extendsToTwo t := by
  obtain ⟨cmp,real,_⟩ := H M
  obtain ⟨t,ht,he⟩ := real s b
  obtain ⟨d,hd,hδ⟩ := cmp s t ht
  obtain rfl := values_unique charts he hd
  refine ⟨t,ht,ext t ?_⟩
  intro c T
  let U := fun i => (charts 2 (characteristic X 2 i)).some
  classical
  let V := Function.update U c T
  have h := congrFun (delta_unique (hδ V) hb) c
  change value M t c (V c) - value M s c (V c) = -w c at h
  rw [hw c (V c),sub_eq_iff_eq_add,neg_add_cancel] at h
  simpa [V] using h

lemma zero_rep : Represents (0 : Cells L 2) 0 := by
  refine ⟨0,rfl,fun _ _ => rfl,?_⟩
  intro c a _
  unfold evaluate lifted
  exact map_zero _

lemma rep_sub {v w : Cells L 2} {h k : H2 L} (p : Represents v h) (q : Represents w k) :
    Represents (v-w) (h-k) := by
  obtain ⟨z,rfl,hz,ez⟩ := p
  obtain ⟨y,rfl,hy,ey⟩ := q
  refine ⟨z-y,rfl,?_,?_⟩
  · intro a ha
    change z.val a - y.val a = 0
    rw [hz a ha,hy a ha,sub_zero]
  · intro c a ha
    rw [Pi.sub_apply,← ez c a ha,← ey c a ha]
    unfold evaluate lifted
    exact map_sub _ _ _

def Closed (w : Cells L 2) : Prop :=
  ∀ (d : Cell X 3) (P : Presentation d) (b : X) (p : Q b (P.F (center 3))),
    ∑ i, P.sign i • lifted L (p.trans ⟦P.route i⟧) (w (P.cell i)) = 0

def Existence (L : LocalSystems.integral.{0,u} X) : Prop :=
  ∀ w : Cells L 2, Closed w → ∃ k, Represents w k

def Detection (L : LocalSystems.integral.{0,u} X) : Prop :=
  ∀ k : H2 L, Represents (0 : Cells L 2) k → k = 0

def Exactness (L : LocalSystems.integral.{0,u} X) : Prop :=
  ∀ w : Cells L 2, Represents w 0 ↔ ∃ b, Delta b w

lemma compare_sections (M : Coefficients inc) (charts : Charts inc)
    (H : Difference.result inc) (s t : Section inc 1)
    (v w : Cells M.L 2) (hv : ∀ c T, v c = value M s c T) (hw : ∀ c T, w c = value M t c T) :
    ∃ b, Delta b (v-w) := by
  obtain ⟨cmp,_,adj⟩ := H M
  obtain ⟨r,_,hr,he⟩ := adj s t
  obtain ⟨b,_,hb⟩ := cmp t r hr
  let T := fun c => (charts 2 (characteristic X 2 c)).some
  have e : v - w = fun c => value M r c (T c) - value M t c (T c) := by
    funext c
    rw [Pi.sub_apply,hv c (T c),hw c (T c),he]
  exact ⟨b,e.symm ▸ hb T⟩

section Cone
open unitInterval P202.HurewiczOne P202Specs.HurewiczOne
open Filter Topology

def radialPoint (r t : I) : Disk 2 :=
  radius (Difference.rim (Set.projIcc 0 1 zero_le_one (t.val / r.val))) r

lemma radial_cont : Continuous (fun p : I × I => radialPoint p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1.val = 0
  · unfold ContinuousAt
    change Tendsto _ _ (𝓝 (p.1.val • _))
    rw [hp,zero_smul]
    apply squeeze_zero_norm (a := fun q : I × I => q.1.val)
    · intro q
      change ‖q.1.val • (Difference.rim _).val‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
      exact mul_le_of_le_one_right q.1.property.1 (mem_closedBall_zero_iff.mp (Difference.rim _).property)
    · exact hp ▸ (show Continuous (fun q : I × I => q.1.val) by fun_prop).continuousAt (x := p)
  · exact (continuous_subtype_val.comp continuous_fst).continuousAt.smul
      ((continuous_subtype_val.comp (Difference.rim.continuous.comp continuous_projIcc)).continuousAt.comp
        ((continuous_subtype_val.comp continuous_snd).continuousAt.div
          (continuous_subtype_val.comp continuous_fst).continuousAt hp))

lemma radial_sides (t : I) : radialPoint t t = radialPoint t 0 := by
  by_cases h : t.val = 0
  · have : t = 0 := Subtype.ext h
    rw [this]
  unfold radialPoint
  rw [div_self h,show (0:I).val = 0 by rfl,zero_div]
  have he (i : I) : Set.projIcc 0 1 zero_le_one i.val = i := by simp
  rw [show Set.projIcc 0 1 zero_le_one 1 = (1:I) from he 1,
    show Set.projIcc 0 1 zero_le_one 0 = (0:I) from he 0, Difference.rim.target,Difference.rim.source]

theorem filling : ∃ a, Filling a := by
  let F : C(Convexity.StdSimplex ℝ (Fin 3),Disk 2) :=
    ⟨fun z => radialPoint (squareSum z) (squareLast z),
      radial_cont.comp (f := fun z => (squareSum z, squareLast z)) (squareSum.continuous.prodMk squareLast.continuous)⟩
  refine ⟨(simplexEquiv (TopCat.of (Disk 2)) 2).symm F,?_,?_,?_⟩
  · unfold vertex
    rw [Equiv.apply_symm_apply]
    have h : squareSum (.single 0) = 0 := by
      apply Subtype.ext
      change (Convexity.StdSimplex.single (R := ℝ) (0 : Fin 3)).weights 1 +
        (Convexity.StdSimplex.single (R := ℝ) (0 : Fin 3)).weights 2 = 0
      simp
    change radialPoint (squareSum _) _ = _
    rw [h]
    unfold radialPoint; rw [Path.source]
  · apply (simplexEquiv (TopCat.of (Disk 2)) 1).injective
    rw [P202.SingularChains.simplexEquiv_face,Equiv.apply_symm_apply,simplexEquiv_path]
    apply ContinuousMap.ext
    intro w
    change radialPoint (squareSum (faceInclusion 0 w)) (squareLast (faceInclusion 0 w)) =
      Difference.rim (Convexity.StdSimplex.homeomorphI w)
    rw [(squareSum_faces w).1,(squareLast_faces w).1,radialPoint,Path.target]
    simp
  · apply (simplexEquiv (TopCat.of (Disk 2)) 1).injective
    rw [P202.SingularChains.simplexEquiv_face,P202.SingularChains.simplexEquiv_face,
      Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro w
    change radialPoint (squareSum (faceInclusion 1 w)) (squareLast (faceInclusion 1 w)) =
      radialPoint (squareSum (faceInclusion 2 w)) (squareLast (faceInclusion 2 w))
    rw [(squareSum_faces w).2.1,(squareSum_faces w).2.2,(squareLast_faces w).2.1,
      (squareLast_faces w).2.2,radial_sides]
end Cone

open P202.HurewiczOne P202Specs.HurewiczOne unitInterval
open Path.Homotopic.Quotient
abbrev Co (L : LocalSystems.integral.{0,u} X) (n : ℕ) :=
  LocalSystems.Cochain (X := TopCat.of X) L n
abbrev Sim (Y : Type*) [TopologicalSpace Y] (n : ℕ) := Simplex (TopCat.of Y) n
variable {Y : Type} [TopologicalSpace Y] {b : X} {n : ℕ}

def image (f : C(Y,X)) (a : Sim Y n) : Sim X n :=
  (simplexEquiv (TopCat.of X) n).symm (f.comp (simplexEquiv (TopCat.of Y) n a))

def test (f : C(Y,X)) (k : ∀ y, Q b (f y)) (z : Co L n) (a : Sim Y n) : Coeff L b :=
  lifted L (k (vertex a 0)) (z (image f a))

lemma test_face (f : C(Y,X)) (k : ∀ y, Q b (f y))
    (hk : ∀ {i j} (p : Path i j), (k i).trans (mk (p.map f.continuous)) = k j)
    (z : Co L 1) (a : Sim Y 2) (i : Fin 3) :
    lifted L (k (vertex a 0))
      ((LocalSystems.faceTransport (X := TopCat.of X) L i (image f a)).symm
        (z (face i (image f a)))) = test f k z (face i a) := by
  let p := (straightPath (initial (Opposite.op (SimplexCategory.mk 2)))
    (faceInclusion i (.single 0))).map (simplexEquiv (TopCat.of Y) 2 a).continuous
  erw [test,← hk p,back_trans]
  rfl

lemma stokes (f : C(Y,X)) (k : ∀ y, Q b (f y))
    (hk : ∀ {i j} (p : Path i j), (k i).trans (mk (p.map f.continuous)) = k j)
    (z : Co L 1) (a : Sim Y 2) :
    test f k (δ L 1 z) a =
      test f k z (face 0 a) - test f k z (face 1 a) + test f k z (face 2 a) := by
  unfold test
  change lifted L _ (LocalSystems.coboundary (X := TopCat.of X) L 1 z (image f a)) = _
  rw [Compare.coboundary_eval,Fin.sum_univ_three]
  unfold lifted
  simp only [map_add,map_zsmul]
  have e := fun i => test_face f k hk z a i
  unfold test lifted at e
  erw [e 0,e 1,e 2]
  norm_num [sub_eq_add_neg]

def radial (f : C(Disk n,X)) (i : Disk n) := mk ((radius i).map f.continuous)

lemma coherent (f : C(Disk n,X)) {i j} (p : Path i j) :
    (radial f i).trans (mk (p.map f.continuous)) = radial f j := by
  let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
    ⟨(center n).val,(center n).property⟩
  unfold radial
  rw [← mk_trans,← Path.map_trans]
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic _ _).map f)

def readPath (z : Co L 1) (p : C(I,X)) : Coeff L (p 0) :=
  Convexity.StdSimplex.homeomorphI_single_zero ▸
    (show Coeff L (p (Convexity.StdSimplex.homeomorphI (.single 0))) from
      z (pathSimplex (X := TopCat.of X) (show Path (p 0) (p 1) from ⟨p,rfl,rfl⟩)))

def restrictOne (z : Co L 1) : Integral L := fun p => readPath z (forgetGraph.comp p)

lemma read_one (z : Co L 1) (f : C(Disk n,X)) {i j : Disk n} (p : Path i j)
    (hp : ∀ t, f (p t) ∈ skeletonLT X 2) :
    readAt (restrictOne z) f p hp =
      test f (radial f) z (pathSimplex (X := TopCat.of (Disk n)) p) := by
  let g := f.comp p.toContinuousMap
  have aux (t : I) (e : Convexity.StdSimplex.homeomorphI (.single 0) = t)
      (v : Coeff L (g (Convexity.StdSimplex.homeomorphI (.single 0)))) :
      lifted L (radial f (p t)) (e ▸ v : Coeff L (g t)) =
        lifted L (radial f (p (Convexity.StdSimplex.homeomorphI (.single 0)))) v := by
    subst t
    rfl
  exact aux 0 Convexity.StdSimplex.homeomorphI_single_zero
    (z (image f (pathSimplex (X := TopCat.of (Disk n)) p)))

abbrev PS {Y : Type} [TopologicalSpace Y] {x y : Y} (p : Path x y) :=
  pathSimplex (X := TopCat.of Y) p

lemma triangle_of_faces {A : Type*} [AddCommGroup A] (d : Sim (Disk n) 1 → A)
    (h : ∀ a : Sim (Disk n) 2, d (face 0 a) - d (face 1 a) + d (face 2 a) = 0)
    {i j k : Disk n} (p : Path i j) (q : Path j k) (r : Path i k) :
    d (PS p) + d (PS q) = d (PS r) := by
  have nil (x : Disk n) : d (PS (Path.refl x)) = 0 := by
    have e := h (concatenationSimplex (X := TopCat.of (Disk n)) (Path.refl x) (Path.refl x))
    rw [concatenationSimplex_face_zero,concatenationSimplex_face_one,
      concatenationSimplex_face_two,show (Path.refl x).trans (Path.refl x) = Path.refl x by
        ext t; simp,sub_self,zero_add] at e
    exact e
  let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
    ⟨(center n).val,(center n).property⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.trans q) r
  have u := h (homotopyUpper (X := TopCat.of (Disk n)) H)
  have l := h (homotopyLower (X := TopCat.of (Disk n)) H)
  have hu := homotopyUpper_faces (X := TopCat.of (Disk n)) H
  have hl := homotopyLower_faces (X := TopCat.of (Disk n)) H
  have e := h (concatenationSimplex (X := TopCat.of (Disk n)) p q)
  rw [hu.1,hu.2,homotopy_diagonal] at u
  rw [hl.1,hl.2] at l
  rw [concatenationSimplex_face_zero,concatenationSimplex_face_one,
    concatenationSimplex_face_two] at e
  unfold PS at nil ⊢
  rw [nil k,zero_sub,neg_add_eq_zero] at u
  rw [nil i,add_zero,sub_eq_zero] at l
  rw [show ∀ x y z : A, x - y + z = z + x - y by intros; abel,sub_eq_zero] at e
  exact e.trans (by grind)

def OnGraph (z : Co L 2) : Prop :=
  ∀ a : Sim X 2, (∀ y, realize a y ∈ skeletonLT X 2) → z a = 0

lemma disk_rule (z : Co L 1) (hz : OnGraph (δ L 1 z)) (f : C(Disk n,graph X))
    {i j k : Disk n} (p : Path i j) (q : Path j k) (r : Path i k) :
    let F := forgetGraph.comp f
    readAt (restrictOne z) F p (fun t => (f (p t)).property) +
      readAt (restrictOne z) F q (fun t => (f (q t)).property) =
      readAt (restrictOne z) F r (fun t => (f (r t)).property) := by
  intro F
  rw [read_one,read_one,read_one]
  apply triangle_of_faces
  intro a
  rw [← stokes F _ (coherent F)]
  unfold test lifted
  rw [hz (image F a) (fun y => (f (realize a y)).property),map_zero]

lemma nil_read (z : Co L 1) (hz : OnGraph (δ L 1 z)) (f : C(Disk n,graph X))
    (i : Disk n) :
    readAt (restrictOne z) (forgetGraph.comp f) (Path.refl i) (fun _ => (f i).property) = 0 := by
  have e := disk_rule z hz f (Path.refl i) (Path.refl i) (Path.refl i)
  exact add_left_cancel (e.trans (add_zero _).symm)

lemma lift_zero {x y : X} (p : Q x y) {v : Coeff L y} (h : lifted L p v = 0) : v = 0 := by
  apply (LocalSystems.transport (X := TopCat.of X) L p).symm.injective
  rw [map_zero]
  exact h

lemma relative_one (z : Co L 1) (hz : OnGraph (δ L 1 z)) :
    Relative (restrictOne z) := by
  refine ⟨?_,fun _ f _ _ _ p q r => disk_rule z hz f p q r⟩
  intro p hp
  have e : p = ContinuousMap.const _ (p 0) := by
    apply ContinuousMap.ext
    intro t
    let g : I → skeletonLT X 1 := fun s => ⟨_,hp s⟩
    have hg : Continuous g := (continuous_subtype_val.comp p.continuous).subtype_mk _
    let : TopologicalSpace Prop := ⊥
    let : DiscreteTopology Prop := ⟨rfl⟩
    let φ : skeletonLT X 1 → Prop := fun x => x.val = (p 0).val
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
      ((vertex_cont φ).comp hg) (x := 0) (y := t)
    exact Subtype.ext (Eq.mp h rfl)
  rw [e]
  have h := nil_read z hz (ContinuousMap.const _ (p 0)) (center 1)
  unfold readAt lifted at h
  exact lift_zero _ h

lemma rim_stokes (z : Co L 1) (c : Cell X 2) (a : Sim (Disk 2) 2) (ha : Filling a) :
    test (characteristic X 2 c) (radial (characteristic X 2 c)) (δ L 1 z) a =
      readAt (restrictOne z) (characteristic X 2 c) Difference.rim
        (fun t => (attachingMap 2 c (positive t)).property) := by
  rw [stokes _ _ (coherent _),ha.2.1,ha.2.2,sub_add_cancel,read_one]

lemma delta_of_zero (w : Cells L 2) (p : Represents w 0) : ∃ b, Delta b w := by
  obtain ⟨v,hv,gv,ev⟩ := p
  have mem := (QuotientAddGroup.eq_zero_iff _).mp hv
  obtain ⟨z,hz⟩ : ∃ z, δ L 1 z = v.val := mem
  have g : OnGraph (δ L 1 z) := hz.symm ▸ (show OnGraph v.val from gv)
  refine ⟨fun e => readAt (restrictOne z) (characteristic X 1 e) run
    (fun t => (diskMap e (run t)).property),restrictOne z,relative_one z g,?_,?_⟩
  · intro e
    refine ⟨rfl,?_⟩
    have h := disk_rule z g (diskMap e) run run.symm (Path.refl _)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (h.trans (nil_read z g (diskMap e) _)))
  · intro c
    obtain ⟨a,ha⟩ := filling
    rw [← rim_stokes z c a ha,hz]
    exact ev c a ha

def edgeSimplex (p : C(I,graph X)) : Sim X 1 :=
  pathSimplex (X := TopCat.of X) (show Path (p 0).val (p 1).val from ⟨forgetGraph.comp p,rfl,rfl⟩)

lemma edge_inj : Function.Injective (edgeSimplex (X := X)) := by
  intro p q h
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  have e := congrArg (fun s => simplexEquiv (TopCat.of X) 1 s
    (Convexity.StdSimplex.homeomorphI.symm t)) h
  change (p (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.homeomorphI.symm t))).val =
    (q (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.homeomorphI.symm t))).val at e
  rwa [Homeomorph.apply_symm_apply] at e

lemma extend_one (a : Integral L) : ∃ z : Co L 1, restrictOne z = a := by
  classical
  let V := fun s : Sim X 1 => ↥(LocalSystems.Fiber (X := TopCat.of X) L s)
  have local_val (p : C(I,graph X)) : ∃ v : V (edgeSimplex p),
      (Convexity.StdSimplex.homeomorphI_single_zero ▸
       (show Coeff L (p (Convexity.StdSimplex.homeomorphI (.single 0))).val from v) :
        Coeff L (p 0).val) = a p := by
    have aux (t : I) (e : t = 0) : ∃ v : Coeff L (p t).val,
        (e ▸ v : Coeff L (p 0).val) = a p := by
      subst t
      exact ⟨_,rfl⟩
    exact aux _ Convexity.StdSimplex.homeomorphI_single_zero
  choose v hv using local_val
  have ext (s : Sim X 1) : ∃ w : V s, ∀ p (e : edgeSimplex p = s), w = e ▸ v p := by
    by_cases h : ∃ p, edgeSimplex p = s
    · obtain ⟨p,rfl⟩ := h
      refine ⟨v p,fun q e => ?_⟩
      obtain rfl := edge_inj e
      rfl
    exact ⟨0,fun p e => (h ⟨p,e⟩).elim⟩
  choose z hz using ext
  refine ⟨z,?_⟩
  funext p
  have he : z (edgeSimplex p) = v p := hz _ p rfl
  change (Convexity.StdSimplex.homeomorphI_single_zero ▸
    (show Coeff L (p (Convexity.StdSimplex.homeomorphI (.single 0))).val from z (edgeSimplex p)) :
      Coeff L (p 0).val) = a p
  rw [he]
  exact hv p

lemma test_path (z : Co L 1) (f : C(Y,graph X)) (k : ∀ y, Q b (f y).val)
    {i j : Y} (p : Path i j) :
    test (forgetGraph.comp f) k z (PS p) =
      lifted L (k i) (rawVal (restrictOne z) (p.map f.continuous)) := by
  obtain ⟨p,rfl,rfl⟩ := p
  let g := (forgetGraph.comp f).comp p
  have aux (t : I) (e : Convexity.StdSimplex.homeomorphI (.single 0) = t)
      (v : Coeff L (g (Convexity.StdSimplex.homeomorphI (.single 0)))) :
      lifted L (k (p t)) (e ▸ v : Coeff L (g t)) =
        lifted L (k (p (Convexity.StdSimplex.homeomorphI (.single 0)))) v := by
    subst t
    rfl
  exact (aux 0 Convexity.StdSimplex.homeomorphI_single_zero
    (z (edgeSimplex (f.comp p)))).symm

lemma graph_cocycle (z : Co L 1) (ha : Relative (restrictOne z)) : OnGraph (δ L 1 z) := by
  intro s hs
  let A := Convexity.StdSimplex ℝ (Fin 3)
  let f : C(A,graph X) := ⟨fun y => ⟨realize s y,hs y⟩,(realize s).continuous.subtype_mk _⟩
  let F := forgetGraph.comp f
  let a : Sim A 2 := (simplexEquiv (TopCat.of A) 2).symm (.id _)
  let o : A := .single 0
  let k (y : A) := mk ((straightPath (n := Opposite.op (SimplexCategory.mk 2)) o y).map F.continuous)
  have hk {i j : A} (p : Path i j) : (k i).trans (mk (p.map F.continuous)) = k j := by
    unfold k
    rw [← mk_trans,← Path.map_trans]
    exact Path.Homotopic.Quotient.eq.mpr ((show Path.Homotopic _ _ from
      ⟨simplexPathHomotopy _ _⟩).map F)
  obtain ⟨p,q,r,hp,hq,hr,hh⟩ := nullTriangle (TopCat.of A) a
  have e := stokes F k hk z a
  rw [← hp,← hq,← hr] at e
  erw [test_path z f k p,test_path z f k q,test_path z f k r] at e
  have h := raw_join ha (p.map f.continuous) (q.map f.continuous)
  unfold Tri at h
  rw [← Path.map_trans, raw_hom ha (hh.map f)] at h
  rw [← h] at e
  have m (i : A) (v w : Coeff L (F i)) :
      lifted L (k i) (v+w) = lifted L (k i) v + lifted L (k i) w := map_add _ _ _
  erw [m,← back_trans,hk p] at e
  have h0 : test F k (δ L 1 z) a = 0 := by rw [e]; abel
  exact lift_zero (k (vertex a 0)) h0

lemma zero_of_delta {w : Cells L 2} {b : Cells L 1} (hb : Delta b w) : Represents w 0 := by
  obtain ⟨a,ha,_,hw⟩ := hb
  obtain ⟨z,rfl⟩ := extend_one a
  let v : AddMonoidHom.ker (δ L 2) :=
    ⟨δ L 1 z,(Compare.absolute (X := TopCat.of X) L 1).1.2.2.2 z⟩
  refine ⟨v,(QuotientAddGroup.eq_zero_iff _).mpr ?_,graph_cocycle z ha,?_⟩
  · exact (show ∃ t, δ L 1 t = v.val from ⟨z,rfl⟩)
  · intro c s hs
    exact (rim_stokes z c s hs).trans (hw c)

theorem exact_criterion : Exactness L :=
  fun w => ⟨delta_of_zero w,fun ⟨_,h⟩ => zero_of_delta h⟩

/-- The entire set of represented singular classes is invariant under changes
of the section, including changes of the vertex values. -/
theorem independent (M : Coefficients inc) (charts : Charts inc)
    (diff : Difference.result inc) (s t : Section inc 1) (v w : Cells M.L 2)
    (hv : ∀ c T, v c = value M s c T) (hw : ∀ c T, w c = value M t c T)
    (h : H2 M.L) : Represents v h ↔ Represents w h := by
  obtain ⟨b,hb⟩ := compare_sections M charts diff s t v w hv hw
  have p := zero_of_delta hb
  constructor
  · intro q
    simpa using rep_sub q p
  · intro q
    have e := rep_sub q (rep_sub (zero_rep (L := M.L)) p)
    simpa [show w - (0 - (v-w)) = v by abel] using e

/-- All cellular data, together with the zero test in singular cohomology.
The remaining comparison problem is to prove that the represented subset
has precisely one element. -/
def SectionData (inc : ∀ x, D x → E) : Prop :=
  Nonempty (Section inc 1) ∧ Charts inc ∧
  ∃ (M : Coefficients inc) (w : Cells M.L 2), Closed w ∧
    (∀ s : Section inc 1, ∃ v : Cells M.L 2,
      (∀ c T, v c = value M s c T) ∧ (∀ h, Represents v h ↔ Represents w h)) ∧
    (Represents w 0 ↔ Nonempty (Section inc 2)) ∧
    (Represents w 0 → ∀ s : Section inc 1, ∃ t, Agree s t ∧ extendsToTwo t)

theorem sections (hs : Simple D) (base : Result inc) (diff : Difference.result inc) :
    SectionData inc := by
  obtain ⟨charts,⟨s⟩,M,data⟩ := base
  obtain ⟨w,hw,_,_⟩ := data s
  have adjust (hh : Represents w 0) (t : Section inc 1) :
      ∃ r, Agree t r ∧ extendsToTwo r := by
    obtain ⟨v,hv,_,_⟩ := data t
    have p := rep_sub (zero_rep (L := M.L)) ((independent M charts diff t s v w hv hw 0).mpr hh)
    rw [zero_sub,sub_zero] at p
    obtain ⟨b,hb⟩ := delta_of_zero _ p
    refine correction M charts diff t v hv ?_ hb
    intro r hr
    obtain ⟨u,hu,_,he⟩ := data r
    exact he.mp (fun c => let T := (charts 2 (characteristic X 2 c)).some
                          (hu c T).trans (hr c T))
  refine ⟨⟨s⟩,charts,M,w,cocycle hs charts M s w hw,?_,⟨?_,?_⟩,adjust⟩
  · intro t
    obtain ⟨v,hv,_⟩ := data t
    exact ⟨v,hv,independent M charts diff t s v w hv hw⟩
  · intro hh
    obtain ⟨_,_,r,_⟩ := adjust hh s
    exact ⟨r⟩
  · rintro ⟨r⟩
    let t : Section inc 1 := ⟨fun x => r.val (oldSkeletonInclusion X 2 x),
      r.cont.comp (continuous_subtype_val.subtype_mk _)⟩
    obtain ⟨v,hv,_,he⟩ := data t
    have hz : v = 0 := funext (he.mpr ⟨r,fun _ => rfl⟩)
    subst v
    exact (independent M charts diff t s 0 w hv hw 0).mp zero_rep

theorem sphereSections (V : VBundle ℝ X) (m : V.Metric) (hs : Simple (UnitFiber V m)) :
    SectionData (unitInc V m) :=
  sections hs (Loop.sphere V m hs) (Difference.sphere V m hs)

theorem frameSections (V : VBundle ℝ X) (m : V.Metric) (k : ℕ)
    (hs : Simple (FrameFiber V m k)) : SectionData (frameInc V m k) :=
  sections hs (Loop.frames V m k hs) (Difference.frames V m k hs)

lemma assemble (data : SectionData inc)
    (exist : ∀ M : Coefficients inc, Existence M.L)
    (detect : ∀ M : Coefficients inc, Detection M.L) : ClassResult inc := by
  obtain ⟨s,charts,M,w,hw,values,van,adjust⟩ := data
  obtain ⟨h,ph⟩ := exist M w hw
  have unique (k : H2 M.L) : Represents w k ↔ k = h := by
    refine ⟨fun p => ?_,fun e => e.symm ▸ ph⟩
    have t := rep_sub p ph
    rw [sub_self] at t
    exact sub_eq_zero.mp (detect M _ t)
  have eq : h = 0 ↔ Represents w 0 := eq_comm.trans (unique 0).symm
  refine ⟨filling,s,charts,M,h,?_,eq.trans van,fun e => adjust (eq.mp e)⟩
  intro t
  obtain ⟨v,hv,hk⟩ := values t
  exact ⟨v,hv,fun k => (hk k).trans (unique k)⟩


namespace Comparison
open CategoryTheory P202.Homology.CellLocalization
open JointTopology.Homotopy JointTopology.Homotopy.HCover.Spec
open JointTopology.Homotopy.HCellularCover JointTopology.Homotopy.C3_7

variable {x : X} [CWStructure (Total x)]
  {B : Lifted (skeletalSubcomplex X 2) x} (W : Model B L)

lemma one_zero (v : W.dual.X 1) : v = 0 := by
  obtain ⟨b,_⟩ := (HCellularCover.comparison B).2.2.2
    (fun n => ((HCellularCover.comparison B).2.2.1 n).some)
  apply (W.h 1).injective
  apply Subtype.ext
  apply (b 1).ext
  intro i
  exact ((B.label 1).symm i).1.property (show 1 < 2 by decide) |>.elim

lemma homotopy_eq {K : CochainComplex (ModuleCat.{u} ℤ) ℕ}
    {g : K ⟶ K} (h : _root_.Homotopy g (𝟙 K)) (v : K.X 2) (hv : K.d 2 3 v = 0) :
    g.f 2 v = K.d 1 2 (h.hom 2 1 v) + v := by
  rw [h.comm,dNext_eq _ (show (ComplexShape.up ℕ).Rel 2 3 by decide),
    prevD_eq _ (show (ComplexShape.up ℕ).Rel 1 2 by decide)]
  simp [hv]

lemma comm {K J : CochainComplex (ModuleCat.{u} ℤ) ℕ}
    (g : K ⟶ J) (v : K.X 2) (hv : K.d 2 3 v = 0) :
    J.d 2 3 (g.f 2 v) = 0 := by
  rw [← ModuleCat.comp_apply,g.comm,ModuleCat.comp_apply,hv,map_zero]

lemma inverse (v : W.dual.X 2) (hv : W.dual.d 2 3 v = 0) :
    W.hom.hom.f 2 (W.hom.inv.f 2 v) = v := by
  have h := homotopy_eq W.hom.homotopyInvHomId v hv
  rw [one_zero W (W.hom.homotopyInvHomId.hom 2 1 v),map_zero,zero_add] at h
  exact h

lemma primitive (v : W.co.X 2) (hv : W.co.d 2 3 v = 0) (he : W.hom.hom.f 2 v = 0) :
    ∃ t : Co L 1, δ L 1 t = (W.z 2 v).val := by
  let a := W.hom.homotopyHomInvId.hom 2 1 v
  have h := homotopy_eq W.hom.homotopyHomInvId v hv
  change W.hom.inv.f 2 (W.hom.hom.f 2 v) = W.co.d 1 2 a + v at h
  rw [he,map_zero] at h
  have ha : W.co.d 1 2 (-a) = v := by
    rw [map_neg,neg_eq_iff_add_eq_zero]
    exact h.symm
  refine ⟨(W.z 1 (-a)).val,?_⟩
  rw [← ha, W.dz]
  rfl

open P202Specs.Topology CellQuotients CellComparison

abbrev Basis2 (B : Lifted (skeletalSubcomplex X 2) x) :=
  Module.Basis (Index B.sub 2) ℤ (C3_7.C B 2)

def Permuted (d : Basis2 B) : Prop :=
  ∀ i g h, leftC B.act g 2 (d (B.label 2 (i,h))) = d (B.label 2 (i,g*h))

abbrev Routes (x : X) := ∀ i : Cell X 2, Q x (characteristic X 2 i (center 2))

def expandCells (d : Basis2 B) (r : Routes x) (w : Cells L 2) :
    C3_7.C B 2 →ₗ[ℤ] Coeff L x :=
  (Finsupp.linearCombination ℤ (fun j =>
    let i := (B.label 2).symm j
    lifted L ((pathClass i.2).trans (r i.1.val)) (w i.1.val))).comp d.repr.toLinearMap

lemma expand_basis (d : Basis2 B) (r : Routes x) (w : Cells L 2) (i g) :
    expandCells d r w (d (B.label 2 (i,g))) =
      lifted L ((pathClass g).trans (r i.val)) (w i.val) := by
  simp [expandCells]
  rw [Equiv.symm_apply_apply]

lemma equiv (d : Basis2 B) (hd : Permuted d) (r : Routes x) (w : Cells L 2) :
    expandCells d r w ∈ equivariant B L 2 := by
  intro g
  let f := expandCells d r w
  let t := (Top03Specs.LocalSystem.transport L (pathClass g)).symm
  suffices f.comp (leftC B.act g 2).hom = t.toLinearMap.comp f from
    fun c => LinearMap.congr_fun this c
  apply d.ext
  intro j
  obtain ⟨⟨i,h⟩,rfl⟩ := (B.label 2).surjective j
  change expandCells d r w (leftC B.act g 2 (d (B.label 2 (i,h)))) =
    lifted L (pathClass g) (expandCells d r w (d (B.label 2 (i,h))))
  rw [hd i g h,expand_basis,expand_basis,← back_trans,← Path.Homotopic.Quotient.trans_assoc]
  rfl

def cellular (d : Basis2 B) (hd : Permuted d) (r : Routes x) (w : Cells L 2) : W.dual.X 2 :=
  (W.h 2).symm ⟨_,equiv d hd r w⟩

lemma cellular_zero (d : Basis2 B) (hd : Permuted d) (r : Routes x) :
    cellular W d hd r 0 = 0 := by
  apply (W.h 2).injective
  rw [cellular,LinearEquiv.apply_symm_apply,map_zero]
  apply Subtype.ext
  apply d.ext
  intro j
  obtain ⟨⟨i,h⟩,rfl⟩ := (B.label 2).surjective j
  change expandCells d r (0 : Cells L 2) (d (B.label 2 (i,h))) = 0
  rw [expand_basis,Pi.zero_apply,lifted,map_zero]

abbrev absolute (v : W.co.X 2) (hv : W.co.d 2 3 v = 0) : AddMonoidHom.ker (δ L 2) :=
  ⟨(W.z 2 v).val,by
    have h := W.dz 2 v
    rw [hv,map_zero] at h
    exact congrArg Subtype.val h.symm⟩

lemma absolute_graph (v : W.co.X 2) (hv : W.co.d 2 3 v = 0) : OnGraph (absolute W v hv).val := by
  intro a h
  apply (W.z 2 v).property a
  intro y
  change realize a y ∈ (skeletalSubcomplex X 2).carrier
  rw [skeletalSubcomplex_carrier]
  exact h y

lemma relative_lift (z : AddMonoidHom.ker (δ L 2)) (hz : OnGraph z.val) :
    ∃ v : W.co.X 2, ∃ hv : W.co.d 2 3 v = 0, absolute W v hv = z := by
  let a : LocalSystems.RelativeCochain (CellChains.total (skeletalSubcomplex X 2)) L 2 :=
    ⟨z.val,fun s hs => hz s fun y => by
      have h := hs y
      change realize s y ∈ (skeletalSubcomplex X 2).carrier at h
      rwa [skeletalSubcomplex_carrier] at h⟩
  let v := (W.z 2).symm a
  have e : W.z 2 v = a := (W.z 2).apply_symm_apply a
  have hv : W.co.d 2 3 v = 0 := by
    apply (W.z 3).injective
    rw [map_zero,W.dz,e]
    exact Subtype.ext z.property
  refine ⟨v,hv,Subtype.ext ?_⟩
  have he := congrArg Subtype.val e
  exact he

def Evaluates (d : Basis2 B) (r : Routes x) : Prop :=
  ∀ (v : W.co.X 2) (hv : W.co.d 2 3 v = 0)
    (i : Index (skeletalSubcomplex X 2) 2) (a : Sim (Disk 2) 2), Filling a →
    (W.h 2 (W.hom.hom.f 2 v)).val (d (B.label 2 (i,1))) =
      lifted L (r i.val) (evaluate (absolute W v hv) i.val a)

lemma coordinates (d : Basis2 B) (hd : Permuted d) (r : Routes x) (he : Evaluates W d r)
    (v : W.co.X 2) (hv : W.co.d 2 3 v = 0) (w : Cells L 2) :
    W.hom.hom.f 2 v = cellular W d hd r w ↔
      ∀ c a, Filling a → evaluate (absolute W v hv) c a = w c := by
  have basis (i : Index (skeletalSubcomplex X 2) 2) :
      (W.h 2 (cellular W d hd r w)).val (d (B.label 2 (i,1))) =
        lifted L (r i.val) (w i.val) := by
    rw [cellular,LinearEquiv.apply_symm_apply]
    change expandCells d r w _ = _
    rw [expand_basis]
    change lifted L ((Path.Homotopic.Quotient.refl x).trans _) _ = _
    rw [Path.Homotopic.Quotient.refl_trans]
  constructor
  · intro h c a ha
    let i : Index (skeletalSubcomplex X 2) 2 := ⟨c,by change ¬ 2 < 2; decide⟩
    have e := he v hv i a ha
    rw [h,basis] at e
    exact (LocalSystems.transport (X := TopCat.of X) L (r c)).symm.injective e.symm
  · intro h
    apply (W.h 2).injective
    apply Subtype.ext
    apply d.ext
    intro j
    obtain ⟨⟨i,g⟩,rfl⟩ := (B.label 2).surjective j
    obtain ⟨a,ha⟩ := filling
    have e := hd i g 1
    rw [mul_one] at e
    rw [← e,(W.h 2 _).property g,(W.h 2 _).property g,he v hv i a ha,h i.val a ha,basis]

theorem detects (d : Basis2 B) (hd : Permuted d) (r : Routes x) (he : Evaluates W d r) :
    Detection L := by
  rintro _ ⟨z,rfl,hz,ez⟩
  obtain ⟨v,hv,rfl⟩ := relative_lift W z hz
  have e := (coordinates W d hd r he v hv 0).mpr ez
  rw [cellular_zero] at e
  obtain ⟨t,ht⟩ := primitive W v hv e
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t,ht⟩

theorem represents (d : Basis2 B) (hd : Permuted d) (r : Routes x) (he : Evaluates W d r)
    (w : Cells L 2) (hw : W.dual.d 2 3 (cellular W d hd r w) = 0) :
    ∃ k, Represents w k := by
  have hv := comm W.hom.inv _ hw
  exact ⟨_,_,rfl,absolute_graph W _ hv,
    (coordinates W d hd r he _ hv w).mp (inverse W _ hw)⟩

/-- For a basis of lifted three-cells, each boundary is a signed sum of
the chosen lifted two-disks, allowing either overall orientation. -/
def Boundaries (d : Basis2 B) (r : Routes x) : Prop :=
  ∃ e : Module.Basis (Index B.sub 3) ℤ (C3_7.C B 3),
    ∀ j, ∃ (c : Cell X 3) (P : Presentation c) (p : Q x (P.F (center 3)))
      (g : Fin P.n → Pi1 X x) (ε : ℤ),
      (∀ i, (pathClass (g i)).trans (r (P.cell i)) = p.trans (.mk (P.route i))) ∧
      (ε = 1 ∨ ε = -1) ∧
      CellChains.boundary B.sub ℤ ℤ 2 (e j) =
        ε • ∑ i, P.sign i • d (B.label 2 (⟨P.cell i,by change ¬ 2 < 2; decide⟩,g i))

theorem realizes (d : Basis2 B) (hd : Permuted d) (r : Routes x)
    (he : Evaluates W d r) (hb : Boundaries d r) : Existence L := by
  intro w hw
  apply represents W d hd r he w
  apply (W.h 3).injective
  rw [map_zero]
  apply Subtype.ext
  obtain ⟨e,he⟩ := hb
  apply e.ext
  intro j
  obtain ⟨c,P,p,g,ε,hg,hs,h⟩ := he j
  change (W.h 3 (W.dual.d 2 3 (cellular W d hd r w))).val (e j) = 0
  rw [W.dh 2,cellular,LinearEquiv.apply_symm_apply]
  change expandCells d r w (CellChains.boundary B.sub ℤ ℤ 2 (e j)) = 0
  rw [h,map_zsmul,map_sum]
  have u (i : Fin P.n) :
      expandCells d r w (P.sign i • d (B.label 2 (⟨P.cell i,by change ¬ 2 < 2; decide⟩,g i))) =
        P.sign i • lifted L (p.trans (.mk (P.route i))) (w (P.cell i)) := by
    rw [map_zsmul,expand_basis,← hg i]
  simp only [u]
  refine (congrArg (fun y : Coeff L x => ε • y) (hw c P x p)).trans ?_
  rcases hs with rfl | rfl
  · exact one_zsmul _
  · exact (neg_one_zsmul _).trans neg_zero

open Top03.UniversalCoverDeckAction CellChains HSingLocalCover
/-- A normalization goal in ordinary relative chains on the cover. -/
def Normalized (d : Basis2 B) (r : Routes x) : Prop :=
  ∀ (i : Index (skeletalSubcomplex X 2) 2) (a : Sim (Disk 2) 2), Filling a →
    let f := characteristic X 2 i.val
    let p := (r i.val).trans (radial f (vertex a 0))
    ∃ (t : Lift (P := total (skeletalSubcomplex X 2)) x (image f a))
      (y : CoverChains x 3),
      (pathPoint p).val = vertex t.val 0 ∧
      W.p.e.hom.f 2 (d (B.label 2 (i,1))) = C3_7.proj B 2
        (unitChain (P := total (skeletalSubcomplex X 2)) t.val +
          (show CoverChains x 2 from P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) 2 y))

lemma normalized_evaluates (d : Basis2 B) (r : Routes x) (h : Normalized W d r) :
    Evaluates W d r := by
  intro v hv i a ha
  obtain ⟨t,y,ht,e⟩ := h i a ha
  let f := characteristic X 2 i.val
  let p := (r i.val).trans (radial f (vertex a 0))
  have bd := W.R.codifferential 2 (W.z 2 v) y
  let := W.M.actions.leftModule 3
  rw [← W.dz,hv,map_zero, (W.R.cochains (2+1)).map_zero] at bd
  let := W.M.actions.leftModule 2
  rw [W.eval _ _ _ _ e,map_add,← bd, W.R.eval 2 _ t p ht]
  have hzero : ((0 : ↥(annihilator (P := total (skeletalSubcomplex X 2)) W.M L 3))).val y = 0 := rfl
  rw [hzero,add_zero]
  exact back_trans (r i.val) (radial f (vertex a 0)) _

end Comparison
namespace Comparison
open P202Specs.Topology P202.Topology P202.Homology.CellLocalization
open JointTopology.Homotopy JointTopology.Homotopy.HCover.Spec
open JointTopology.Homotopy.HCellularCover JointTopology.Homotopy.C3_7
open SubgroupCover SubgroupCoverConstruction CellQuotients
open Path.Homotopic.Quotient
variable {x : X} [CWStructure (Total x)]
  (B : Lifted (skeletalSubcomplex X 2) x)

open private center_mem from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellularCover

lemma outside {n : ℕ} (hn : 2 ≤ n) (c : Cell (Total x) n) : c ∉ B.sub.cells n := by
  let z : OpenDisk n := ⟨0,by simp⟩
  rw [← center_mem B.sub c z,B.full,skeletalSubcomplex_carrier,← B.sk,
    ← skeletalSubcomplex_carrier,center_mem]
  exact Nat.not_lt.mpr hn

def labelAt {n : ℕ} (hn : 2 ≤ n) (c : Cell (Total x) n) :=
  (B.label n).symm ⟨c,outside B hn c⟩

lemma projects {n : ℕ} (hn : 2 ≤ n) (c : Cell (Total x) n) (t : Disk n) :
    π x (characteristic (Total x) n c t) =
      characteristic X n (labelAt B hn c).1.val t := by
  have h := B.projects n (labelAt B hn c).1 (labelAt B hn c).2 t
  rw [Prod.mk.eta,labelAt,Equiv.apply_symm_apply] at h
  exact h

def baseCell (i : Cell X 2) : Index (skeletalSubcomplex X 2) 2 :=
  ⟨i,by change ¬ 2 < 2; decide⟩

lemma routes : ∃ r : Routes x, ∀ i : Cell X 2,
    mkClass ⊥ (r i) = characteristic (Total x) 2 (B.label 2 (baseCell i,1)).val (center 2) := by
  have h (i : Cell X 2) := Top03.UniversalCoverDeckAction.pathClassBijective x
    (characteristic X 2 i (center 2))
  choose r hr using fun i => (h i).surjective
    ⟨_,B.projects 2 (baseCell i) 1 (center 2)⟩
  exact ⟨r,fun i => congrArg Subtype.val (hr i)⟩

variable [ConnectedSpace X]

lemma point_end {y z : Total x} (p : Q x (π x y)) (hp : mkClass ⊥ p = y)
    (q : Path y z) (hc : Continuous (π x)) :
    mkClass ⊥ (p.trans (mk (q.map hc))) = z := by
  obtain ⟨hl,hp',hs⟩ := HCellCover.localConditions X
  let := hl
  let := hp'
  let := SubgroupCoverConstruction.simplyConnected X hs x
  have lift {w : Total x} (a : Q x (π x w)) (ha : mkClass ⊥ a = w) :
      ∃ b : Path (basepoint (b := x) ⊥) w, mk (b.map hc) = a := by
    obtain ⟨d,rfl⟩ := Quotient.exists_rep a
    exact ⟨⟨⟨prefixClasses ⊥ d,prefixClasses_continuous ⊥ hs d⟩,
      prefixClasses_zero ⊥ d,(prefixClasses_one ⊥ d).trans ha⟩,rfl⟩
  have hz : mkClass ⊥ z.2.out = z := congrArg (Sigma.mk z.1) (Quotient.out_eq z.2)
  obtain ⟨a,ha⟩ := lift p hp
  obtain ⟨b,hb⟩ := lift _ hz
  rw [← ha,← mk_trans,← Path.map_trans,eq.mpr ((SimplyConnectedSpace.paths_homotopic
    (a.trans q) b).map (⟨_,hc⟩ : C(Total x,X))),hb,hz]

lemma continuous_π (x : X) : Continuous (π x) :=
  P202.Topology.coveringContinuous _ _ _ (HCellCover.deckOrbit x).1

def down {c : Cell (Total x) 3} (P : Presentation c) :
    Presentation (labelAt B (by decide) c).1.val where
  F := ⟨fun y => π x (P.F y),(continuous_π x).comp P.F.continuous⟩
  G := ⟨fun y => ⟨π x (P.G y).val,by
    have h := (P.G y).property
    exact (show skeletonLT (Total x) 3 ⊆ π x ⁻¹' skeletonLT X 3 from (B.sk 3).subset) h⟩,
    ((continuous_π x).comp (continuous_subtype_val.comp P.G.continuous)).subtype_mk (fun y => (B.sk 3).subset (P.G y).property)⟩
  start := by
    intro z
    apply Subtype.ext
    change π x (P.G (z,0)).val = _
    rw [P.start]
    exact projects B (by decide) c _
  finish := fun z => congrArg (π x) (P.finish z)
  n := P.n
  disks := P.disks
  cell i := (labelAt B (le_refl 2) (P.cell i)).1.val
  sign := P.sign
  unit := P.unit
  oriented := P.oriented
  rest := by
    intro z hz
    have h := P.rest z hz
    rw [B.sk] at h
    exact h
  onDisk i z := (congrArg (π x) (P.onDisk i z)).trans (projects B _ _ _)

lemma route_point {c : Cell (Total x) 3} (P : Presentation c)
    (p : Q x ((down B P).F (center 3))) (hp : mkClass ⊥ p = P.F (center 3))
    (i : Fin P.n) : mkClass ⊥ (p.trans (mk ((down B P).route i))) =
      characteristic (Total x) 2 (P.cell i) (center 2) := by
  have h := point_end (x := x) (y := P.F (center 3)) p hp (P.route i) (continuous_π x)
  have aux {u v : X} (q : Path u v) {v' : X} (q' : Path u v') (e : ∀ t, q t = q' t)
      (l : Q x u) : mkClass ⊥ (l.trans (mk q)) = mkClass ⊥ (l.trans (mk q')) := by
    have hv : v = v' := by simpa using e 1
    subst v'
    rw [Path.ext (funext e)]
  exact (aux ((down B P).route i) ((P.route i).map (continuous_π x)) (fun _ => rfl) p).trans h

variable {B}
def Reference (B : Lifted (skeletalSubcomplex X 2) x) (r : Routes x) : Prop :=
  ∀ i : Cell X 2, mkClass ⊥ (r i) =
    characteristic (Total x) 2 (B.label 2 (baseCell i,1)).val (center 2)

lemma label_point {r : Routes x} (hr : Reference B r)
    (i : Index (skeletalSubcomplex X 2) 2) (g : Pi1 X x) :
    mkClass ⊥ ((pathClass g).trans (r i.val)) =
      characteristic (Total x) 2 (B.label 2 (i,g)).val (center 2) := by
  rw [← HCover.prependClass,hr,← B.deck,B.act.transport,B.translate,mul_one]
  rfl

def Upstairs (d : Basis2 B) : Prop :=
  ∃ e : Module.Basis (Index B.sub 3) ℤ (C3_7.C B 3),
    ∀ j, ∃ (P : Presentation j.val) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      CellChains.boundary B.sub ℤ ℤ 2 (e j) =
        ε • ∑ i, P.sign i • d ⟨P.cell i,outside B (le_refl 2) (P.cell i)⟩

lemma descend {d : Basis2 B} {r : Routes x} (hr : Reference B r)
    (hu : Upstairs d) : Boundaries d r := by
  obtain ⟨e,he⟩ := hu
  refine ⟨e,fun j => ?_⟩
  obtain ⟨P,ε,hε,h⟩ := he j
  let y := P.F (center 3)
  let p := y.2.out
  have hp : mkClass ⊥ p = y := congrArg (Sigma.mk y.1) (Quotient.out_eq y.2)
  let l (i : Fin P.n) := labelAt B (le_refl 2) (P.cell i)
  have hl (i : Fin P.n) : B.label 2 (l i) = ⟨P.cell i,outside B (le_refl 2) (P.cell i)⟩ :=
    Equiv.apply_symm_apply _ _
  refine ⟨_,down B P,p,fun i => (l i).2,ε,?_,hε,?_⟩
  · intro i
    apply HCover.class_injective
    rw [route_point B P p hp i]
    have u := label_point hr (l i).1 (l i).2
    rw [Prod.mk.eta,hl] at u
    exact u
  · rw [h]
    change _ = ε • ∑ i : Fin P.n, P.sign i • d (B.label 2 (l i))
    simp only [hl]

open Top03.UniversalCoverDeckAction CellChains HSingLocalCover

def DiskChains (W : Model B L) (d : Basis2 B) : Prop :=
  ∀ (j : Index B.sub 2) (a : Sim (Disk 2) 2), Filling a →
    ∃ y : CoverChains x 3,
      W.p.e.hom.f 2 (d j) = C3_7.proj B 2
        (unitChain (P := total (skeletalSubcomplex X 2))
          (image (characteristic (Total x) 2 j.val) a) +
          (show CoverChains x 2 from P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) 2 y))

omit [ConnectedSpace X] in
lemma normalized {d : Basis2 B} {r : Routes x} (hr : Reference B r)
    (W : Model B L) (h : DiskChains W d) : Normalized W d r := by
  intro i a ha
  let j := B.label 2 (i,1)
  let g := characteristic (Total x) 2 j.val
  let f := characteristic X 2 i.val
  let t : Lift (P := total (skeletalSubcomplex X 2)) x (image f a) :=
    ⟨image g a,fun z => B.projects 2 i 1 (realize a z)⟩
  obtain ⟨y,hy⟩ := h j a ha
  refine ⟨t,y,?_,hy⟩
  change mkClass ⊥ ((r i.val).trans (radial f (vertex a 0))) = g (vertex a 0)
  rw [ha.1]
  have e : radial f (center 2) = .refl (f (center 2)) := by
    have e : radius (center 2) = Path.refl (center 2) := by
      ext u
      simp [radius,center]
    rw [radial,e]
    rfl
  rw [e,trans_refl]
  exact hr i.val

lemma comparison {d : Basis2 B} (hd : Permuted d) (W : Model B L)
    (hc : DiskChains W d) (hu : Upstairs d) : Existence L ∧ Detection L := by
  obtain ⟨r,hr⟩ := routes B
  have he := normalized_evaluates W d r (normalized hr W hc)
  exact ⟨realizes W d hd r he (descend hr hu),detects W d hd r he⟩
end Comparison
namespace Components
open CategoryTheory Set KTheoryFoundations.RelativeObstructionStages
open private subcomplex_skeleton from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

abbrev Part (X : Type u) [TopologicalSpace X] := Set.range (connectedComponent (α := X))
def tag (x : X) : Part X := ⟨connectedComponent x,x,rfl⟩

lemma same {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (f : C(Y,X)) (i j : Y) :
    tag (f i) = tag (f j) :=
  Subtype.ext (connectedComponent_eq ((isPreconnected_range f.continuous).subset_connectedComponent
    (mem_range_self i) (mem_range_self j)))

def part (i : Part X) : Subcomplex X where
  cells n := {c | tag (characteristic X n c (center n)) = i}
  contains_closures := by
    intro n c h x hx
    let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
      ⟨(center n).val,(center n).property⟩
    rw [P202.Topology.closureOpenCell] at hx
    obtain ⟨t,rfl⟩ := hx
    have ht : tag (characteristic X n c t) = i := (same (characteristic X n c) t (center n)).trans h
    obtain ⟨m,d,z,hz⟩ := mem_iUnion₂.mp (show characteristic X n c t ∈
      ⋃ m, ⋃ d, openCell X m d by rw [CWStructure.cover]; trivial)
    let : ContractibleSpace (Disk m) := (convex_closedBall _ _).contractibleSpace
      ⟨(center m).val,(center m).property⟩
    exact mem_iUnion₂.mpr ⟨m,⟨d,(same (characteristic X m d) _ (interiorInclusion m z)).trans
      ((congrArg tag hz).trans ht)⟩,z,hz⟩

lemma mem {i : Part X} {x : X} : x ∈ (part i).carrier ↔ tag x = i := by
  constructor
  · intro h
    obtain ⟨n,c,t,rfl⟩ := mem_iUnion₂.mp h
    let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
      ⟨(center n).val,(center n).property⟩
    exact (same (characteristic X n c.val) (interiorInclusion n t) (center n)).trans c.property
  · rintro rfl
    obtain ⟨n,c,t,rfl⟩ := mem_iUnion₂.mp (show x ∈ ⋃ m, ⋃ d, openCell X m d by
      rw [CWStructure.cover]; trivial)
    let : ContractibleSpace (Disk n) := (convex_closedBall _ _).contractibleSpace
      ⟨(center n).val,(center n).property⟩
    exact mem_iUnion₂.mpr ⟨n,⟨c,same (characteristic X n c) (center n) (interiorInclusion n t)⟩,t,rfl⟩

local instance cw (i : Part X) : CWStructure (part i) := subcomplexCWStructure (part i)
local instance conn (i : Part X) : ConnectedSpace (part i) := by
  obtain ⟨_,x,rfl⟩ := i
  apply Subtype.connectedSpace
  have h : (part (tag x)).carrier = connectedComponent x := by
    ext y
    rw [mem,← connectedComponent_eq_iff_mem]
    exact Subtype.ext_iff
  erw [h]
  exact isConnected_connectedComponent

def inclusion (i : Part X) : TopCat.of (part i) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
abbrev coeff (L : LocalSystems.integral.{0,u} X) (i : Part X) :=
  LocalSystems.pullback (inclusion i) L
variable {n : ℕ}
def res (z : Co L n) (i : Part X) : Co (coeff L i) n :=
  fun a => z (postcompose (inclusion i) a)

lemma res_d (z : Co L n) (i : Part X) : res (δ L n z) i = δ (coeff L i) n (res z i) := by
  have h := ((Compare.maps (K := L) (L := coeff L i) (inclusion i) n).2 (𝟙 _)).1.2 z
  exact h.symm

lemma lift_simplex (a : Sim X n) :
    ∃ (i : Part X) (t : Sim (part i) n), postcompose (inclusion i) t = a := by
  let i := tag (vertex a 0)
  let f : C(Convexity.StdSimplex ℝ (Fin (n+1)),part i) :=
    ⟨fun y => ⟨realize a y,mem.mpr (same (realize a) y (.single 0))⟩,
      (realize a).continuous.subtype_mk (fun y => mem.mpr (same (realize a) y (.single 0)))⟩
  exact ⟨i,(simplexEquiv (TopCat.of (part i)) n).symm f,rfl⟩

lemma res_ext {z w : Co L n} (h : ∀ i, res z i = res w i) : z = w := by
  funext a
  obtain ⟨i,t,rfl⟩ := lift_simplex a
  exact congrFun (h i) t

lemma glue_co (z : ∀ i : Part X, Co (coeff L i) n) :
    ∃ w : Co L n, ∀ i, res w i = z i := by
  let V := fun a : Sim X n => ↥(LocalSystems.Fiber (X := TopCat.of X) L a)
  have aux (a : Sim X n) : ∃ v : V a, ∀ i (t : Sim (part i) n)
      (e : postcompose (inclusion i) t = a), v = e ▸ (show V (postcompose (inclusion i) t) from z i t) := by
    obtain ⟨i,t,rfl⟩ := lift_simplex a
    refine ⟨z i t,?_⟩
    intro j s e
    have ij : j = i := (mem.mp (vertex s 0).property).symm.trans
      ((congrArg (fun p : Sim X n => tag (vertex p 0)) e).trans (mem.mp (vertex t 0).property))
    subst j
    have st : s = t := by
      apply (simplexEquiv _ _).injective
      apply ContinuousMap.ext
      intro y
      exact Subtype.ext (congrArg (fun p : Sim X n => realize p y) e)
    subst s
    rfl
  choose w hw using aux
  exact ⟨w,fun i => funext fun t => hw _ i t rfl⟩

lemma skeleton (i : Part X) (k : ℕ) :
    skeletonLT (part i) k = (Subtype.val : part i → X) ⁻¹' skeletonLT X k :=
  subcomplex_skeleton (part i) k

def big (i : Part X) {c : Cell (part i) 3} (P : Presentation c) :
    Presentation (X := X) c.val where
  F := (inclusion i).hom.comp P.F
  G := ⟨fun y => ⟨(P.G y).val.val,(skeleton i 3).subset (P.G y).property⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp P.G.continuous)).subtype_mk
      (fun y => (skeleton i 3).subset (P.G y).property)⟩
  start z := Subtype.ext (congrArg (fun t : skeletonLT (part i) 3 => t.val.val) (P.start z))
  finish z := congrArg Subtype.val (P.finish z)
  n := P.n
  disks := P.disks
  cell j := (P.cell j).val
  sign := P.sign
  unit := P.unit
  oriented := P.oriented
  rest z hz := (skeleton i 2).subset (P.rest z hz)
  onDisk j z := congrArg Subtype.val (P.onDisk j z)

def cells (w : Cells L 2) (i : Part X) : Cells (coeff L i) 2 := fun c => w c.val

lemma closed {w : Cells L 2} (h : Closed w) (i : Part X) : Closed (cells w i) := by
  intro c P b p
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  refine Eq.trans ?_ (h c.val (big i P) b.val ((Path.Homotopic.Quotient.mk p).map (inclusion i).hom))
  apply Finset.sum_congr rfl
  intro j _
  rw [back_trans,back_trans]
  rfl

lemma restrict_cycle (z : AddMonoidHom.ker (δ L 2)) (i : Part X) :
    δ (coeff L i) 2 (res z.val i) = 0 := by
  rw [← res_d, show δ L 2 z.val = 0 from z.property]
  rfl

def restrictZ (z : AddMonoidHom.ker (δ L 2)) (i : Part X) : AddMonoidHom.ker (δ (coeff L i) 2) :=
  ⟨_,restrict_cycle z i⟩

lemma restrict_graph {z : Co L 2} (i : Part X) (h : OnGraph z) : OnGraph (res z i) :=
  fun a ha => h (postcompose (inclusion i) a) (fun y => (skeleton i 2).subset (ha y))

lemma ev (z : AddMonoidHom.ker (δ L 2)) (i : Part X) (c : Cell (part i) 2)
    (a : Sim (Disk 2) 2) : evaluate (restrictZ z i) c a = evaluate z c.val a := by
  rfl

theorem detect (h : ∀ i : Part X, Detection (coeff L i)) : Detection L := by
  rintro _ ⟨z,rfl,hz,ez⟩
  have loc (i : Part X) : ∃ t, δ (coeff L i) 1 t = res z.val i := by
    have p : Represents (0 : Cells (coeff L i) 2) (QuotientAddGroup.mk (restrictZ z i)) := by
      refine ⟨_,rfl,restrict_graph i hz,?_⟩
      intro c a ha
      rw [ev]
      exact ez c.val a ha
    exact (QuotientAddGroup.eq_zero_iff _).mp (h i _ p)
  choose t ht using loc
  obtain ⟨u,hu⟩ := glue_co t
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨u,?_⟩
  change δ L 1 u = z.val
  apply res_ext
  intro i
  rw [res_d,hu,ht]

theorem exists_class (h : ∀ i : Part X, Existence (coeff L i)) : Existence L := by
  intro w hw
  have loc (i : Part X) : ∃ z : AddMonoidHom.ker (δ (coeff L i) 2), OnGraph z.val ∧
      ∀ c a, Filling a → evaluate z c a = cells w i c := by
    obtain ⟨_,z,_,hz,ez⟩ := h i _ (closed hw i)
    exact ⟨z,hz,ez⟩
  choose z hz ez using loc
  obtain ⟨u,hu⟩ := glue_co (L := L) (fun i => (z i).val)
  have hc : δ L 2 u = 0 := by
    apply res_ext
    intro i
    rw [res_d,hu]
    exact (z i).property
  let v : AddMonoidHom.ker (δ L 2) := ⟨u,hc⟩
  refine ⟨_,v,rfl,?_,?_⟩
  · intro a ha
    obtain ⟨i,t,rfl⟩ := lift_simplex a
    change res u i t = 0
    rw [hu]
    exact hz i t (fun y => (skeleton i 2).symm.subset (ha y))
  · intro c a ha
    let i := tag (characteristic X 2 c (center 2))
    let d : Cell (part i) 2 := ⟨c,rfl⟩
    have e : restrictZ v i = z i := Subtype.ext (hu i)
    have eq := ev v i d a
    rw [e,ez i d a ha] at eq
    exact eq.symm

open P202.Homology.CellLocalization JointTopology.Homotopy.HCover.Spec
open JointTopology.Homotopy.HCellularCover JointTopology.Homotopy.C3_7

def Geometry : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {x : X} [CWStructure (Total x)] {B : Lifted (skeletalSubcomplex X 2) x}
    {L : LocalSystems.integral.{0,u} X} (W : Model B L),
    ∃ d : Comparison.Basis2 B, Comparison.Permuted d ∧ Comparison.DiskChains W d ∧
      Comparison.Upstairs d

lemma connected_case [ConnectedSpace X] (h : Geometry.{u}) (L : LocalSystems.integral.{0,u} X) :
    Existence L ∧ Detection L := by
  let x : X := Classical.arbitrary _
  obtain ⟨⟨S,⟨B⟩⟩,model⟩ := prove_comparison (skeletalSubcomplex X 2) x L
  obtain ⟨W,_⟩ := model B
  obtain ⟨d,hd,hc,hu⟩ := h W
  exact Comparison.comparison hd W hc hu

lemma all_cases (h : Geometry.{u}) (L : LocalSystems.integral.{0,u} X) :
    Existence L ∧ Detection L :=
  ⟨exists_class (fun i => (connected_case h (coeff L i)).1),
   detect (fun i => (connected_case h (coeff L i)).2)⟩

theorem from_geometry (h : Geometry.{u}) : sphereType.{u} ∧ framesType.{u} := by
  constructor
  · intro X _ _ V m hs
    exact assemble (sphereSections V m hs) (fun M => (all_cases h M.L).1)
      (fun M => (all_cases h M.L).2)
  · intro X _ _ V m k hs
    exact assemble (frameSections V m k hs) (fun M => (all_cases h M.L).1)
      (fun M => (all_cases h M.L).2)
end Components
namespace Comparison
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.SingularChains P202Specs.CellularChains
open JointTopology.Homotopy.HCover.Spec JointTopology.Homotopy.HCellularCover
open P202.Homology.CellularDegrees.ConnectingBridge
open Incidence CellQuotients JointTopology.Homotopy P202.Homology.CellLocalization
abbrev Source := upPair.{u} (spherePair 2)
abbrev absH := homologyFunctor.{0,0,u} ℤ ℤ 2

def sphereIso : (referenceDiskPair.{u} 3).sub ≅ Source.{u}.space :=
  TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph 2)

def sourceClass : Orientation.{u} 3 → (ℤ ≃ₗ[ℤ] (H 2).obj Source.{u}) := fun o => by
  let : IsEmpty Source.{u}.sub := ⟨fun z => z.property⟩
  let π := projection (ordinaryFunctor ℤ ℤ) Source.{u}
  let : IsIso π := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  exact ((o.trans (referenceDiskConnectingIso ℤ ℤ 2 (by decide)).toLinearEquiv).trans
    (absH.mapIso sphereIso).toLinearEquiv).trans
    (asIso (homologyMap π 2)).toLinearEquiv

lemma sign (f g : Orientation.{u} 2) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ f 1 = ε • g 1 := by
  let e := f.trans g.symm
  have he (n : ℤ) : e n = n * e 1 := by
    simpa only [smul_eq_mul,mul_one] using e.map_smul n 1
  have hu : IsUnit (e 1) :=
    isUnit_of_dvd_one ⟨e.symm 1,by rw [mul_comm,← he,e.apply_symm_apply]⟩
  refine ⟨e 1,Int.isUnit_iff.mp hu,?_⟩
  rw [← show g (e 1) = f 1 from g.apply_symm_apply _,← map_zsmul g,zsmul_eq_mul,Int.cast_id,mul_one]

variable (A : Subcomplex X)
def attach (c : Cell X 3) : C(Sphere 3,(layer A 2).space) :=
  ⟨fun t => ⟨(attachingMap 3 c t).val,.inr (attachingMap 3 c t).property⟩,
    (continuous_subtype_val.comp (attachingMap 3 c).continuous).subtype_mk _⟩

lemma attaching_boundary (c : Index A 3) (o : Orientation.{u} 3)
    (hf : Set.MapsTo (attach A c.val) (spherePair 2).subspace (layer A 2).subspace) :
    CellChains.boundary A ℤ ℤ 2
      ((H 3).map (CellQuotients.diskMap A 3 c) (o 1)) =
    (H 2).map (fromSmall (P := spherePair 2) (Q := layer A 2) (attach A c.val) hf)
      (sourceClass o 1) := by
  let f := fromSmall (P := spherePair 2) (Q := layer A 2) (attach A c.val) hf
  let F := ordinaryFunctor ℤ ℤ
  have h : homologyMap (projection F Source) 2 ≫ (H 2).map f =
      absH.map f.map ≫ homologyMap (projection F (layer A 2)) 2 := by
    change homologyMap _ _ ≫ homologyMap _ _ = homologyMap _ _ ≫ homologyMap _ _
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun m => homologyMap m 2) (projection_map F f)
  have e : (CellQuotients.diskMap A 3 c).restrict ≫ CellChains.lower A 3 =
      sphereIso.hom ≫ f.map := rfl
  have nat := P202.Homology.pairConnecting_natural ℤ ℤ (CellQuotients.diskMap A 3 c) 2
  have nat' : pairConnecting ℤ ℤ (referenceDiskPair 3) 2 ≫
      absH.map (CellQuotients.diskMap A 3 c).restrict =
      (H 3).map (CellQuotients.diskMap A 3 c) ≫ pairConnecting ℤ ℤ (layer A 3) 2 := nat
  have square : (H 3).map (CellQuotients.diskMap A 3 c) ≫
      pairConnecting ℤ ℤ (layer A 3) 2 ≫ absH.map (CellChains.lower A 3) ≫
      homologyMap (projection F (layer A 2)) 2 =
      pairConnecting ℤ ℤ (referenceDiskPair 3) 2 ≫ absH.map sphereIso.hom ≫
      homologyMap (projection F Source) 2 ≫ (H 2).map f := by
    rw [h,← Category.assoc,← nat',Category.assoc,← Category.assoc (absH.map _),
      ← Functor.map_comp,e,Functor.map_comp,Category.assoc]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom square) (o 1)

def faceDisk (c : Cell X 2) : C(Disk 2,(layer A 2).space) :=
  ⟨fun z => ⟨characteristic X 2 c z,.inr ((diskToSkeleton X CWStructure.boundary_lands 2 c z).property)⟩,
    (characteristic X 2 c).continuous.subtype_mk _⟩

lemma signed_attach {c : Cell X 3} (P : Presentation c) :
    ∃ (s : Fin P.n → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
    (∃ o, Oriented.{0} P.disks s o) ∧
    Signed P.disks s (Q := layer A 2) (attach A c) (fun i => faceDisk A (P.cell i)) := by
  obtain ⟨s,hu,h0,o,ho⟩ := sourceSigns.{0,u} 2 (by decide) _ (.inl rfl) P.n P.disks
  let G : C(Sphere 3 × unitInterval,(layer A 2).space) :=
    ⟨fun z => ⟨(P.G z).val,.inr (P.G z).property⟩,
      (continuous_subtype_val.comp P.G.continuous).subtype_mk _⟩
  refine ⟨s,hu,h0,ho.signed _ _ _ G ?_ (fun _ h => False.elim h) ?_ ?_⟩
  · intro z
    exact Subtype.ext (congrArg (fun y : skeletonLT X 3 => y.val) (P.start z))
  · intro z hz
    exact Or.inr (show (P.G (z,1)).val ∈ skeletonLT X 2 by rw [P.finish]; exact P.rest z hz)
  · intro i z
    exact Subtype.ext ((P.finish _).trans (P.onDisk i z))

variable {x : X} [CWStructure (Total x)] {B : Lifted (skeletalSubcomplex X 2) x}

lemma zsum {Y : Type*} [AddCommGroup Y] {n : ℕ} (ε : ℤ) (s : Fin n → ℤ) (f : Fin n → Y) :
    ε • (∑ i, s i • f i) = ∑ i, s i • ε • f i := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]

lemma upstairs (o : ∀ n, Orientation.{u} n)
    (b : ∀ n, Module.Basis (Index B.sub n) ℤ (C3_7.C B n))
    (hb : ∀ n c, b n c = (H n).map (CellQuotients.diskMap B.sub n c) (o n 1)) :
    Upstairs (B := B) (b 2) := by
  refine ⟨b 3,fun j => ?_⟩
  obtain ⟨P⟩ := presentations j.val
  obtain ⟨s,hu,h0,t,_,hf,ha,eq⟩ := signed_attach B.sub P
  obtain ⟨ε,hε,et⟩ := sign ((sourceClass (o 3)).trans t) (o 2)
  refine ⟨{P with sign := s,unit := hu,oriented := h0},ε,hε,?_⟩
  rw [hb,attaching_boundary B.sub j (o 3) hf,eq]
  change t (sourceClass (o 3) 1) = _ at et
  rw [et]
  change _ = ε • ∑ i : Fin P.n, s i • b 2 ⟨P.cell i,outside B (le_refl 2) (P.cell i)⟩
  erw [zsum ε s (fun i => b 2 ⟨P.cell i,outside B (le_refl 2) (P.cell i)⟩)]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,hb]
  rfl
end Comparison
namespace DiskGenerator
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.CellularDegrees
open P202.Homology.CellularDegrees P202.Homology.CellularDegrees.ConnectingBridge
open P202Specs.Topology P202.HurewiczOne P202Specs.HurewiczOne unitInterval
open JointTopology.Homotopy.HCellularCover
abbrev D2 := referenceDiskPair.{u} 2

def point : C(Sphere 2,D2.{u}.sub) :=
  ⟨fun z => ⟨ULift.up (boundaryInclusion 2 z),mem_sphere_zero_iff_norm.mp z.property⟩,
   (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

def angle : C(D2.{u}.sub,AddCircle (1:ℝ)) := by
  let f : C(D2.{u}.sub,Sphere 2) :=
    ⟨fun z => ⟨z.val.down.val,mem_sphere_zero_iff_norm.mpr z.property⟩,
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _⟩
  have hc : Continuous asCircle := by
    unfold asCircle
    apply Continuous.subtype_mk
    have h : Continuous (fun z : Sphere 2 => (z.val 0 : ℂ) + (z.val 1 : ℂ) * Complex.I) := by fun_prop
    exact h.congr (by intro z; exact Complex.re_add_im ⟨z.val 0,z.val 1⟩)
  exact ⟨_,(AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm.continuous.comp
    (hc.comp f.continuous)⟩

abbrev base := point.{u} (positive 0)
def loopWind : Pi1 D2.{u}.sub base →* Multiplicative ℤ where
  toFun g := AddCircle.windingNumberIso _ (FundamentalGroup.map angle base g.unop)
  map_one' := by simp
  map_mul' g h := by rw [MulOpposite.unop_mul,map_mul,map_mul,mul_comm]

lemma wind_one : (loopWind (loopClass (around point.{u}))).toAdd = 1 := by
  let γ := (around point.{u}).map angle.continuous
  let f : C(I,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have h : (fun r : ℝ => (r : AddCircle (1:ℝ))) ∘ f = γ := by
    funext t
    change (t.val : AddCircle (1:ℝ)) =
      (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm (asCircle (positive t))
    rw [asCircle_positive,Homeomorph.symm_apply_apply]
  have hw := AddCircle.windingNumber_eq_div γ f h
  change AddCircle.windingNumber (.of (.mk γ)) = 1
  exact_mod_cast (show (AddCircle.windingNumber (.of (.mk γ)) : ℝ) = 1 by
    rw [hw]; simp [f])

lemma measure : ∃ μ : Chains ℤ D2.{u}.sub 1 →+ ℤ,
    μ (pathChain (X := D2.sub) (around point)) = 1 ∧
    ∀ y, μ (boundary ℤ ℤ D2.sub 1 y) = 0 := by
  have ep (x : D2.{u}.sub) : ∃ t, point (positive t) = x := by
    obtain ⟨t,ht⟩ := positive_surjective
      ⟨x.val.down.val,mem_sphere_zero_iff_norm.mpr x.property⟩
    exact ⟨t,congrArg point ht⟩
  choose t ht using ep
  let l (x : D2.{u}.sub) : Path base x :=
    ((around point).subpath 0 (t x)).cast (Path.source _).symm (ht x).symm
  let m := (Abelianization.lift loopWind.{u}).toAdditiveLeft
  refine ⟨m.comp (connectorChain (X := D2.sub) l).toAddMonoidHom,?_,?_⟩
  · rw [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,connectorChain_pathChain,
      connectorClass_loop]
    exact wind_one
  · intro y
    have e := LinearMap.congr_fun (connectorChain_boundary (X := D2.sub) l) y
    exact (congrArg m e).trans m.map_zero

open P202Specs.SpheresDisks (classOf)
abbrev K := ordinaryComplex ℤ ℤ D2.{u}.sub
abbrev circ := simplexChainZ ℤ ℤ D2.{u}.sub 1 (pathSimplex (X := D2.sub) (around point)) 1

lemma fill {M : ChainComplex (ModuleCat.{u} ℤ) ℤ} {k j : ℤ} (hj : j = k + 1)
    (a : M.cycles k) (ha : M.homologyπ k a = 0) :
    ∃ y, M.d j k y = M.iCycles k a := by
  have h : (ComplexShape.down ℤ).prev k = j := (ComplexShape.down ℤ).prev_eq' (by simp [hj])
  rw [← h]
  exact (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (M.sc k) _).mp ha

lemma primitive_cycle (M : ChainComplex (ModuleCat.{u} ℤ) ℤ)
    (z : M.X 1) (hz : M.d 1 0 z = 0) (μ : M.X 1 →+ ℤ)
    (hm : μ z = 1) (hy : ∀ y, μ (M.d 2 1 y) = 0) (g : ℤ ≃ₗ[ℤ] M.homology 1) :
    IsUnit (g.symm (classOf ℤ M 1 z hz)) := by
  let a : M.cycles 1 := M.cyclesMk z 0 ((ComplexShape.down ℤ).next_eq' (by simp)) hz
  have ea : M.iCycles 1 a = z := HomologicalComplex.i_cyclesMk M z 0 ((ComplexShape.down ℤ).next_eq' (by simp)) hz
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective (M.homologyπ 1)).mp inferInstance (g 1)
  let n := g.symm (classOf ℤ M 1 z hz)
  have hn : M.homologyπ 1 (a - n • b) = 0 := by
    rw [map_sub,map_zsmul,hb,← map_zsmul g,zsmul_eq_mul,Int.cast_id,mul_one]
    exact sub_eq_zero.mpr (g.apply_symm_apply _).symm
  obtain ⟨y,e⟩ := fill (M := M) (j := 2) (by decide) _ hn
  change M.d 2 1 y = M.iCycles 1 (a - n • b) at e
  have h := hy y
  rw [e,map_sub,map_zsmul,ea,map_sub,map_zsmul,hm,zsmul_eq_mul,Int.cast_id,sub_eq_zero] at h
  exact isUnit_of_dvd_one ⟨_,h⟩

lemma differential (Y : TopCat.{u}) (n : ℕ) (z : (ordinaryComplex ℤ ℤ Y).X ((n+1:ℕ):ℤ)) :
    (ordinaryNonnegativeIso ℤ ℤ Y n).hom ((ordinaryComplex ℤ ℤ Y).d _ _ z) =
    boundary ℤ ℤ Y n ((ordinaryNonnegativeIso ℤ ℤ Y (n+1)).hom z) := by
  have h := congrArg (fun f => f ((ordinaryNonnegativeIso ℤ ℤ Y (n+1)).hom z))
    (P202.SingularChains.ordinary_boundary ℤ ℤ Y n)
  simp only [ModuleCat.comp_apply,Iso.hom_inv_id_apply] at h
  exact h

lemma circ_cycle : K.{u}.d 1 0 circ = 0 := by
  apply (ordinaryNonnegativeIso ℤ ℤ D2.sub 0).toLinearEquiv.injective
  rw [map_zero]
  refine (differential D2.sub 0 circ).trans ?_
  rw [circ,simplexChainZ,Iso.inv_hom_id_apply]
  exact loop_is_cycle (X := D2.sub) _ (around point)

lemma oriented (g : ℤ ≃ₗ[ℤ] K.{u}.homology 1) :
    IsUnit (g.symm (classOf ℤ K 1 circ circ_cycle)) := by
  obtain ⟨μ,hμ,hy⟩ := measure.{u}
  refine primitive_cycle K circ circ_cycle
    (μ.comp (ordinaryNonnegativeIso ℤ ℤ D2.sub 1).hom.hom.toAddMonoidHom) ?_ ?_ g
  · change μ ((ordinaryNonnegativeIso ℤ ℤ D2.sub 1).hom circ) = 1
    rw [circ,simplexChainZ,Iso.inv_hom_id_apply]
    exact hμ
  · intro y
    exact (congrArg μ (differential D2.sub 1 y)).trans (hy _)

lemma choose_orientation (o : Orientation.{u} 2) : ∃ t : Orientation.{u} 2,
    pairConnecting ℤ ℤ D2 1 (t 1) = classOf ℤ K 1 circ circ_cycle := by
  let g := o.trans (referenceDiskConnectingIso ℤ ℤ 1 (by decide)).toLinearEquiv
  have h := g.apply_symm_apply (classOf ℤ K 1 circ circ_cycle)
  rcases Int.isUnit_iff.mp (oriented g) with e | e
  · erw [e] at h
    exact ⟨o,h⟩
  · erw [e] at h
    exact ⟨(LinearEquiv.neg ℤ).trans o,h⟩

abbrev up (a : Sim (Disk 2) 2) : Simplex D2.{u}.space 2 :=
  (simplexEquiv D2.space 2).symm ⟨fun t => ULift.up (realize a t),
    continuous_uliftUp.comp (realize a).continuous⟩

lemma rim_bd (a : Sim (Disk 2) 2) (ha : Filling a) :
    ((ordinaryFunctor ℤ ℤ).map D2.{u}.inclusion).f 1 circ =
      (ordinaryComplex ℤ ℤ D2.space).d 2 1 (simplexChainZ ℤ ℤ D2.space 2 (up a) 1) := by
  refine (simplexChainZ_map ℤ ℤ D2.inclusion 1 (pathSimplex (X := D2.sub) (around point)) 1).trans ?_
  apply (ordinaryNonnegativeIso ℤ ℤ D2.space 1).toLinearEquiv.injective
  refine Eq.trans ?_ (differential D2.space 1 _).symm
  simp only [simplexChainZ,Iso.toLinearEquiv_apply,Iso.inv_hom_id_apply]
  rw [P202.SingularChains.boundary_single]
  let lift (s : Sim (Disk 2) 1) : Simplex D2.{u}.space 1 :=
    (simplexEquiv D2.space 1).symm ⟨fun t => ULift.up (realize s t),
      continuous_uliftUp.comp (realize s).continuous⟩
  have h (j : Fin 3) : face j (up.{u} a) = lift (face j a) := rfl
  change _ = ∑ i : Fin 3, (-1 : ℤ)^i.val • Finsupp.single (face i (up.{u} a)) (1:ℤ)
  rw [Fin.sum_univ_three,h,h,h,ha.2.1,ha.2.2]
  norm_num only [Fin.val_zero,Fin.val_one,Fin.reduceFinMk,pow_zero,pow_one,neg_one_sq,one_zsmul,neg_smul,one_smul]
  rw [show (-1:ℤ)^(2:Fin 3).val = 1 by decide,one_zsmul,add_assoc,neg_add_cancel,add_zero]
  rfl

abbrev rel (a : Sim (Disk 2) 2) := relativeSimplexChain ℤ ℤ D2.{u} 2 (up a) 1

lemma rel_cycle (a : Sim (Disk 2) 2) (ha : Filling a) :
    (ordinary ℤ ℤ D2.{u}).d 2 1 (rel a) = 0 := by
  let p := projection (ordinaryFunctor ℤ ℤ) D2.{u}
  let z := simplexChainZ ℤ ℤ D2.{u}.space 2 (up a) 1
  have h := congrArg (fun f => f z) (p.comm 2 1)
  change (ordinary ℤ ℤ D2).d 2 1 (rel a) =
    p.f 1 ((ordinaryComplex ℤ ℤ D2.space).d 2 1 z) at h
  rw [h,← rim_bd a ha]
  exact congrArg (fun f => f 1 circ)
    (congrArg (fun f => f.f) (Limits.cokernel.condition (inclusion (ordinaryFunctor ℤ ℤ) D2.{u})))

lemma disk_class (o : Orientation.{u} 2)
    (ho : pairConnecting ℤ ℤ D2 1 (o 1) = classOf ℤ K 1 circ circ_cycle)
    (a : Sim (Disk 2) 2) (ha : Filling a) :
    classOf ℤ (ordinary ℤ ℤ D2) 2 (rel a) (rel_cycle a ha) = o 1 := by
  apply (referenceDiskConnectingIso ℤ ℤ 1 (by decide)).toLinearEquiv.injective
  change pairConnecting ℤ ℤ D2 1 _ = pairConnecting ℤ ℤ D2 1 _
  let h := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ D2.{u}
  rw [ho,pairConnecting_eq ℤ ℤ D2 1 h]
  have hc : K.{u}.d 1 ((ComplexShape.down ℤ).next 1) circ = 0 := by
    rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 1 0 by simp)]
    exact circ_cycle
  have hf := P202.ChainLES.lift_formula _ h 2 1 (by simp)
    (rel a) (rel_cycle a ha) (simplexChainZ ℤ ℤ D2.space 2 (up a) 1) rfl
    circ (rim_bd a ha) hc
  refine hf.trans ?_
  apply congrArg (K.homologyπ 1)
  apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  exact (HomologicalComplex.i_cyclesMk K circ _ rfl hc).trans
    (HomologicalComplex.i_cyclesMk K circ 0 ((ComplexShape.down ℤ).next_eq' (by simp)) circ_cycle).symm

open JointTopology.Homotopy JointTopology.Homotopy.HCover.Spec
open JointTopology.Homotopy.C3_7 JointTopology.CellQuotients JointTopology.CellChains
open P202.Homology.CellLocalization Top03.UniversalCoverDeckAction Incidence

variable {x : X} [CWStructure (Total x)] (B : Lifted (skeletalSubcomplex X 2) x)
abbrev lay := layer B.sub 2
abbrev F := ordinaryFunctor.{0,0,u} ℤ ℤ

def into : lay B ⟶ total B.sub where
  map := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  mapsTo := by
    intro a ha
    rcases ha with h | h
    · exact h
    · change a.val ∈ B.sub.carrier
      rw [B.full,skeletalSubcomplex_carrier,← B.sk]
      exact h

variable {B} (W : Model B L)

lemma filtered :
    ∃ z : group B.sub ℤ ℤ 2 ⟶ (ordinary ℤ ℤ (lay B)).cycles 2,
      z ≫ (ordinary ℤ ℤ (lay B)).homologyπ 2 = 𝟙 _ ∧
      W.p.e.hom.f 2 = z ≫ (ordinary ℤ ℤ (lay B)).iCycles 2 ≫
        (relativeMap F (into B)).f 2 ≫ (ordinaryDegreeIso ℤ ℤ (total B.sub) 2).hom := by
  obtain ⟨t,ht,z,hz,h⟩ := W.p.filtered 2
  refine ⟨z,h,?_⟩
  let p := P202Specs.RelativeFundamentalClass.Triple.tripleProjection (show (stagePair B.sub 3).subspace ⊆ (layer B.sub 2).subspace from
    fun _ hx => Or.inl hx)
  have e : toUnion B.sub 3 = p ≫ into B := rfl
  rw [ht]
  change t ≫ ((relativeFunctor F).map (toUnion B.sub 3)).f 2 ≫ _ = _
  rw [e,Functor.map_comp,HomologicalComplex.comp_f,← Category.assoc]
  rw [Category.assoc]
  have eq := congrArg (fun a => a ≫ (relativeMap F (into B)).f 2 ≫
    (ordinaryDegreeIso ℤ ℤ (total B.sub) 2).hom) hz
  simp only [Category.assoc] at eq ⊢
  exact eq

lemma difference (o : Orientation.{u} 2)
    (ho : pairConnecting ℤ ℤ D2 1 (o 1) = classOf ℤ K 1 circ circ_cycle)
    (j : Index B.sub 2) (a : Sim (Disk 2) 2) (ha : Filling a) :
    ∃ y : (ordinary ℤ ℤ (total B.sub)).X 3,
    W.p.e.hom.f 2 ((H 2).map (CellQuotients.diskMap B.sub 2 j) (o 1)) =
      (ordinaryDegreeIso ℤ ℤ (total B.sub) 2).hom
        ((relativeMap F (CellQuotients.diskMap B.sub 2 j ≫ into B)).f 2 (rel a) +
         (ordinary ℤ ℤ (total B.sub)).d 3 2 y) := by
  obtain ⟨z,hz,hf⟩ := filtered W
  let M := ordinary ℤ ℤ (lay B)
  let N := ordinary ℤ ℤ D2.{u}
  let m := relativeMap F (CellQuotients.diskMap B.sub 2 j)
  let k := relativeMap F (into B)
  let v : M.homology 2 := (H 2).map (CellQuotients.diskMap B.sub 2 j) (o 1)
  let t : N.cycles 2 := N.cyclesMk (rel a) 1 ((ComplexShape.down ℤ).next_eq' (by simp)) (rel_cycle a ha)
  have ht : N.iCycles 2 t = rel a :=
    i_cyclesMk N (rel a) 1 ((ComplexShape.down ℤ).next_eq' (by simp)) (rel_cycle a ha)
  have et : N.homologyπ 2 t = o 1 := disk_class o ho a ha
  have e : M.homologyπ 2 (z v - cyclesMap m 2 t) = 0 := by
    rw [map_sub,← ModuleCat.comp_apply z, hz,← ModuleCat.comp_apply,← homologyπ_naturality,
      ModuleCat.comp_apply,et]
    exact sub_self v
  obtain ⟨y,hy⟩ := fill (M := M) (j := 3) (by decide) _ e
  rw [map_sub,← ModuleCat.comp_apply (cyclesMap m 2),cyclesMap_i,ModuleCat.comp_apply,ht] at hy
  have h : M.iCycles 2 (z v) = m.f 2 (rel a) + M.d 3 2 y := by rw [hy]; abel
  refine ⟨k.f 3 y,?_⟩
  rw [hf]
  change (ordinaryDegreeIso ℤ ℤ (total B.sub) 2).hom (k.f 2 (M.iCycles 2 (z v))) = _
  rw [h,map_add,← ModuleCat.comp_apply (k.f 3),k.comm,ModuleCat.comp_apply]
  have comp : relativeMap F (CellQuotients.diskMap B.sub 2 j ≫ into B) = m ≫ k :=
    (relativeFunctor F).map_comp _ _
  rw [comp]
  rfl

open HSingLocalCover Top03.UniversalCoverDeckAction

lemma push_disk (j : Index B.sub 2) (a : Sim (Disk 2) 2) :
    (ordinaryDegreeIso ℤ ℤ (total B.sub) 2).hom
      ((relativeMap F (CellQuotients.diskMap B.sub 2 j ≫ into B)).f 2 (rel a)) =
    C3_7.proj B 2 (unitChain (P := total (skeletalSubcomplex X 2))
      (image (characteristic (Total x) 2 j.val) a)) := by
  let f := CellQuotients.diskMap B.sub 2 j ≫ into B
  let s := image (characteristic (Total x) 2 j.val) a
  have e : (relativeMap F f).f 2 (rel a) = relativeSimplexChain ℤ ℤ (total B.sub) 2 s 1 :=
    relativeSimplexChain_map ℤ ℤ f 2 (up a) 1
  rw [e,relativeSimplexChain,← ModuleCat.comp_apply,P202.RelativeSingularChains.ordinary_degree,
    ModuleCat.comp_apply,simplexChainZ]
  erw [Iso.inv_hom_id_apply]

lemma push_boundary (v : (ordinary ℤ ℤ (total B.sub)).X 3) :
    ∃ y : CoverChains x 3, (ordinaryDegreeIso ℤ ℤ (total B.sub) 2).hom
      ((ordinary ℤ ℤ (total B.sub)).d 3 2 v) =
      C3_7.proj B 2 (boundary ℤ ℤ (CoverCat x) 2 y) := by
  obtain ⟨y,hy⟩ := C3_7.proj_surj B 3 ((ordinaryDegreeIso ℤ ℤ (total B.sub) 3).hom v)
  refine ⟨y,?_⟩
  let A := total B.sub
  have e := congrArg (fun f => f ((ordinaryDegreeIso ℤ ℤ A 3).hom v))
    (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ A 2)
  simp only [ModuleCat.comp_apply,Iso.hom_inv_id_apply] at e
  refine e.trans ?_
  change (nonnegative ℤ ℤ A).d 3 2 ((ordinaryDegreeIso ℤ ℤ A 3).hom v) = _
  change C3_7.proj B 3 y = (ordinaryDegreeIso ℤ ℤ A 3).hom v at hy
  rw [← hy]
  exact congrArg (fun f => f y) ((projection (chainFunctor ℤ ℤ) A).comm 3 2)

theorem geometry : Components.Geometry.{u} := by
  intro X _ _ _ x _ B L W
  obtain ⟨_,_,ex,make⟩ := HCellularCover.comparison B
  obtain ⟨t,ht⟩ := choose_orientation (ex 2).some
  let o : ∀ n, Orientation.{u} n := Function.update (fun n => (ex n).some) 2 t
  have ho : pairConnecting ℤ ℤ D2 1 (o 2 1) = classOf ℤ K 1 circ circ_cycle := by
    simpa [o] using ht
  obtain ⟨b,hb,perm,_⟩ := make o
  refine ⟨b 2,perm 2,?_,Comparison.upstairs (B := B) o b hb⟩
  intro j a ha
  obtain ⟨v,hv⟩ := difference W (o 2) ho j a ha
  obtain ⟨y,hy⟩ := push_boundary (B := B) v
  refine ⟨y,?_⟩
  rw [hb]
  refine hv.trans ?_
  rw [map_add, push_disk,hy,map_add]
end DiskGenerator

theorem sphere : sphereType.{u} := (Components.from_geometry DiskGenerator.geometry).1

theorem frames : framesType.{u} := (Components.from_geometry DiskGenerator.geometry).2
end JointTopology.Bundles.Loop.Obstruction
