import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerLiftedRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleHomology

noncomputable section
namespace IndexGeometry.TOP08.LayerRows
open JointTopology SideMorse TestSphere Set CategoryTheory DiskCopies
open JointTopology.Surgery.SDeckAction.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem cut_eq : cutType := by
  intro d q r R J K W V h
  exact h

theorem outside_eq : outsideType := by
  intro d q r R J K W V h f
  unfold Outside
  rw [h,f]

variable {d q r : ℕ} {R : Region.{0} d} {J : Height R}
variable {E : Type} [TopologicalSpace E] (p : E → R.W.X) (W : Window J q (r+1))

lemma rim_outside {F : Sheet R (r+2) q} (hF : F ∈ W.faces)
    (u : HandleData.Sphere (r+2)) (v : disk q) (hv : v ∈ (diskPair q).subspace) :
    F (u,OneLayer.coord q v) ∈ Outside W := by
  have emb := (layerMarkings W.low).2 F hF
  refine ⟨emb.2.1 (mem_range_self _),?_⟩
  simp only [mem_iUnion]
  rintro ⟨G,hG,t,e⟩
  unfold axis at e
  have eg := freeSeparate W.low G hG F hF _ _ e
  subst G
  have eq : (Crossing.disk (0 : HandleData.V q)).val = v.val :=
    congrArg (fun w => w.2.val) (emb.1.injective e)
  change ‖v.val‖ = 1 at hv
  rw [← eq, Surgery.CrossingProof.disk_zero, norm_zero] at hv
  exact zero_ne_one hv

lemma meridian_exists (hp : regularCover p) {F : Sheet R (r+2) q} (hF : F ∈ W.faces) :
    ∃ x, Meridian p W F x := by
  let u : HandleData.Sphere (r+2) := ⟨EuclideanSpace.single 0 (1 : ℝ),by simp⟩
  have mark := (layerMarkings W.low).2 F hF
  let f : disk q → R.W.X := fun v => F (u,OneLayer.coord q v)
  have cf : Continuous f :=
    mark.1.continuous.comp (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))
  let : ContractibleSpace (disk q) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 : ℝ)).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace (disk q) :=
    Convex.locallyPathConnectedSpace _ (convex_closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 : ℝ))
  let v : disk q := ⟨0,by simp⟩
  obtain ⟨e,he⟩ := hp.1.1 (f v)
  obtain ⟨a,⟨_,ha⟩,_⟩ := (P202.Topology.covering_to_library hp.1).existsUnique_continuousMap_lifts
    ⟨f,cf⟩ v e he
  have lift (w) : p (a w) = f w := congrFun ha w
  have mem (w) : a w ∈ fullLift p (Cut W) := by
    change p (a w) ∈ Cut W
    rw [lift]
    exact mark.2.1 (mem_range_self _)
  let g : diskPair q ⟶ LevelPair p W :=
    ⟨TopCat.ofHom ⟨fun w => ⟨a w,mem w⟩,a.continuous.subtype_mk _⟩,by
      intro w hw
      change p (a w) ∈ Outside W
      rw [lift]
      exact rim_outside W hF u w hw⟩
  obtain ⟨L⟩ := (P202.SpheresDisks.diskHomology ℤ ℤ q q).1 rfl
  refine ⟨_,u,g,L.symm 1,?_,lift,rfl⟩
  apply DiskCopies.pullGenerator L
  simp [IsGenerator]
  exact Function.bijective_id

lemma axis_neg {T : Sheet R (q+1) (r+1)} {x : Classes p W} (hx : AxisClass p W T x) :
    AxisClass p W T (-x) := by
  obtain ⟨f,z,hz,hp,rfl⟩ := hx
  refine ⟨f,-z,?_,hp,map_neg (pushH q f).hom z⟩
  unfold IsGenerator
  simp only [smul_neg]
  exact (Equiv.neg _).bijective.comp hz

def axes : Set (Classes p W) := {x | ∃ T ∈ W.nextFeet, AxisClass p W T x}

lemma listOfClosure {x : Classes p W} (hx : x ∈ AddSubgroup.closure (axes p W)) :
    ∃ l : List (Classes p W), (∀ y ∈ l, y ∈ axes p W) ∧ l.sum = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨[x],by simpa,by simp⟩
  | zero => exact ⟨[],by simp,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs,rfl⟩ := ha
    obtain ⟨t,ht,rfl⟩ := hb
    exact ⟨s ++ t,fun y hy => (List.mem_append.mp hy).elim (hs y) (ht y),List.sum_append⟩
  | neg a hmem ha =>
    obtain ⟨s,hs,rfl⟩ := ha
    refine ⟨s.map Neg.neg,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨T,hT,h⟩ := hs x hx
      exact ⟨T,hT,axis_neg p W h⟩
    · clear hs hmem
      induction s with
      | nil => simp
      | cons a l ih => simp [ih,add_comm]

open JointTopology.Surgery.SDeckHomology.Spec HomologicalComplex
open P202Specs.ChainLES P202Specs.RelativeFundamentalClass.Triple
open MorseData

abbrev Lower := sublevel J.h W.b

lemma incoming_subset : range R.lo ⊆ Lower W := by
  have le := layerLe W.low
  rw [← J.bottom]
  exact fun x hx => (show J.h x = 0 from hx).le.trans le

abbrev seqLower := liftedSequence p univ (incoming_subset W)

theorem exactLower : DegreewiseShortExact (seqLower p W) :=
  (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ (incoming_subset W)).2.choose

abbrev UpperGroup := H (liftedPair p univ (Lower W)) (↑(q+1 : ℕ))
abbrev LowerGroup := H (liftedPair p (Lower W) (range R.lo)) q

abbrev delta : UpperGroup p W ⟶ LowerGroup p W :=
  connecting (exactLower p W) (↑(q+1 : ℕ)) q (by simp) ≫
    pushH q (HandleHomology.flat p (A := range R.lo) (subset_univ (Lower W))).hom

theorem delta_onto [SimplyConnectedSpace E] (hp : regularCover p)
    (van : LayerRemoval.Vanishes R q) : Function.Surjective (delta p W) := by
  let a := ((relativeHomologyFunctor ℤ ℤ q).mapIso
    (HandleHomology.flat p (A := range R.lo) (subset_univ (Lower W)))).toLinearEquiv
  intro x
  obtain ⟨y,rfl⟩ := a.surjective x
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ (exactLower p W)).homology_exact₁
      (↑(q+1 : ℕ)) q (by simp))
  obtain ⟨z,hz⟩ := (ex y).mp ((van p hp q le_rfl).elim _ _)
  exact ⟨z,congrArg a hz⟩

open OneLayer

lemma onto_inc {A B C : Set R.W.X} (ab : A ⊆ B) (bc : B ⊆ C) (i : ℤ)
    (h : Subsingleton (H (liftedPair p C B) i)) :
    Function.Surjective (pushH i (inc p A bc)) := by
  let e : DegreewiseShortExact (liftedSequence p C ab) :=
    (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ ab).2.choose
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ e).homology_exact₂ i)
  intro x
  obtain ⟨y,hy⟩ := (ex x).mp (h.elim _ _)
  refine ⟨pushH i (HandleHomology.flat p (A := A) bc).hom y,?_⟩
  rw [← ModuleCat.comp_apply]
  unfold pushH
  rw [← Functor.map_comp]
  exact hy

lemma sub_mono {a b : ℝ} (le : a ≤ b) : sublevel J.h a ⊆ sublevel J.h b :=
  fun _ hx => le_trans hx le

def Advances (J : Height R) (p : E → R.W.X) (i : ℤ) (a b : ℝ) : Prop :=
  ∃ le : a ≤ b, ∀ A, A ⊆ sublevel J.h a →
    Function.Surjective (pushH i (inc p A (sub_mono (J := J) le)))

lemma Advances.trans {i : ℤ} {a b c : ℝ} (f : Advances J p i a b) (g : Advances J p i b c) :
    Advances J p i a c := by
  obtain ⟨ab,f⟩ := f
  obtain ⟨bc,g⟩ := g
  refine ⟨ab.trans bc,fun A h => ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := g A (h.trans (sub_mono ab)) x
  obtain ⟨z,rfl⟩ := f A h y
  refine ⟨z,?_⟩
  rw [← ModuleCat.comp_apply]
  unfold pushH
  rw [← Functor.map_comp]
  rfl

def HighPieces (J : Height R) (p : E → R.W.X) (q : ℕ) : Prop :=
  ∀ {k j : ℕ} {a b : ℝ}, q+1 < k → Piece J a b k j →
    Subsingleton (H (liftedPair p (sublevel J.h b) (sublevel J.h a)) (↑(q+1 : ℕ)))

lemma advancesBatch (h : HighPieces J p q) {a b : ℝ} {k n g}
    (L : Batch J k a b n g) (hk : q+1 < k) : Advances J p (↑(q+1 : ℕ)) a b := by
  induction L with
  | single P =>
    exact ⟨P.interval.2.1.le,fun _ ha => onto_inc p ha _ _ (h hk P)⟩
  | join _ _ _ l t => exact l.trans p t

lemma advancesRuns (h : HighPieces J p q) {a b : ℝ} {xs}
    (L : Runs J a b xs) (large : ∀ x ∈ xs, q+1 < x.1) :
    Advances J p (↑(q+1 : ℕ)) a b := by
  induction L with
  | nil a =>
    refine ⟨le_rfl,fun A _ => ?_⟩
    change Function.Surjective (pushH _ (𝟙 (liftedPair p (sublevel J.h a) A)))
    unfold pushH
    rw [CategoryTheory.Functor.map_id]
    exact Function.surjective_id
  | cons L _ ih =>
    exact (advancesBatch p h L (large _ (List.mem_cons_self ..))).trans p
      (ih fun x hx => large x (List.mem_cons_of_mem _ hx))

abbrev Middle := sublevel J.h W.c
abbrev MiddleGroup := H (liftedPair p (Middle W) (Lower W)) (↑(q+1 : ℕ))
abbrev extendMiddle : MiddleGroup p W ⟶ UpperGroup p W :=
  pushH _ (inc p (Lower W) (subset_univ (Middle W)))

lemma extend_onto (high : HighPieces J p q) : Function.Surjective (extendMiddle p W) := by
  obtain ⟨le,h⟩ := advancesRuns p high W.later W.large
  have top : sublevel J.h 1 = univ := eq_univ_of_forall fun x => (J.bounds x).2
  have g : ∀ V : Set R.W.X, V = sublevel J.h 1 → ∀ m : Middle W ⊆ V,
      Function.Surjective (pushH (↑(q+1 : ℕ)) (inc p (Lower W) m)) := by
    rintro _ rfl _
    exact h _ (sub_mono (layerLe W.high))
  exact g univ top.symm _

abbrev middleBoundary : MiddleGroup p W ⟶ LowerGroup p W :=
  extendMiddle p W ≫ delta p W

theorem middle_onto [SimplyConnectedSpace E] (hp : regularCover p)
    (van : LayerRemoval.Vanishes R q) (high : HighPieces J p q) :
    Function.Surjective (middleBoundary p W) :=
  (delta_onto p W hp van).comp (extend_onto p W high)

def cutIn {D : Set R.W.X} (sub : Outside W ⊆ D) :
    LevelPair p W ⟶ liftedPair p (Lower W) D :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val,(show J.h (p x.val) = W.b from x.property).le⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ h => sub h⟩

def relax {D : Set R.W.X} (sub : range R.lo ⊆ D) :
    liftedPair p (Lower W) (range R.lo) ⟶ liftedPair p (Lower W) D :=
  ⟨𝟙 _,fun _ h => sub h⟩

/-- Reduce to a comparison after deleting lower cocores and to generators
of the actual upper batch. The generating set may be empty. -/
theorem row_of_comparison [SimplyConnectedSpace E] (hp : regularCover p)
    (van : LayerRemoval.Vanishes R q) (high : HighPieces J p q)
    {D : Set R.W.X} (outside : Outside W ⊆ D) (bottom : range R.lo ⊆ D)
    (inject : Function.Injective (pushH q (cutIn p W outside)))
    (onto : Function.Surjective (pushH q (relax p W bottom)))
    (S : Set (MiddleGroup p W)) (gen : AddSubgroup.closure S = ⊤)
    (boundary : ∀ x ∈ S, ∃ y ∈ axes p W,
      pushH q (cutIn p W outside) y = pushH q (relax p W bottom) (middleBoundary p W x))
    {F : Sheet R (r+2) q} (hF : F ∈ W.faces) : Row p W F := by
  let a := (pushH q (cutIn p W outside)).hom.toAddMonoidHom
  let b := (middleBoundary p W ≫ pushH q (relax p W bottom)).hom.toAddMonoidHom
  let G := AddSubgroup.closure (axes p W)
  have sub : AddSubgroup.closure S ≤ (G.map a).comap b := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    obtain ⟨y,hy,e⟩ := boundary x hx
    exact ⟨y,AddSubgroup.subset_closure hy,e⟩
  rw [gen] at sub
  obtain ⟨m,hm⟩ := meridian_exists p W hp hF
  obtain ⟨x,hx⟩ := (onto.comp (middle_onto p W hp van high)) (a m)
  obtain ⟨y,hy,e⟩ : b x ∈ G.map a := sub (AddSubgroup.mem_top x)
  have eq : y = m := inject (e.trans hx)
  subst y
  obtain ⟨l,hl,el⟩ := listOfClosure p W hy
  exact ⟨l,hl,el.symm ▸ hm⟩

lemma emptyMiddle (empty : W.b = W.c) : Subsingleton (MiddleGroup p W) := by
  let Q := liftedPair p (Middle W) (Lower W)
  let i : ℤ := ↑(q+1 : ℕ)
  have hz : pushH i (𝟙 Q) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    intro x
    change p x.val ∈ Lower W
    unfold Lower
    rw [empty]
    exact x.property
  unfold pushH at hz
  rw [(relativeHomologyFunctor ℤ ℤ i).map_id] at hz
  have z (x : H Q i) : x = 0 := congrArg (fun f : H Q i ⟶ H Q i => f x) hz
  exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma row_of_empty [SimplyConnectedSpace E] (hp : regularCover p)
    (van : LayerRemoval.Vanishes R q) (high : HighPieces J p q)
    (empty : W.b = W.c) {D : Set R.W.X} (outside : Outside W ⊆ D) (bottom : range R.lo ⊆ D)
    (inject : Function.Injective (pushH q (cutIn p W outside)))
    (onto : Function.Surjective (pushH q (relax p W bottom)))
    {F : Sheet R (r+2) q} (hF : F ∈ W.faces) : Row p W F := by
  refine row_of_comparison p W hp van high outside bottom inject onto ∅ ?_
    (fun _ hx => False.elim hx) hF
  apply top_unique
  intro x _
  rw [(emptyMiddle p W empty).elim x 0]
  exact AddSubgroup.zero_mem _

/-- The comparison needs surjectivity only. A deformation of the
deleted lower region downstairs suffices, even for a disconnected lift. -/
lemma relax_onto (hp : regularCover p) {D : Set R.W.X} (bottom : range R.lo ⊆ D)
    (sub : D ⊆ Lower W) {K} (hk : CoreData.Strong {x : D | x.val ∈ range R.lo} K) :
    Function.Surjective (pushH q (relax p W bottom)) := by
  let j : ℤ := (q : ℤ) - 1
  let e : DegreewiseShortExact (liftedSequence p (Lower W) bottom) :=
    (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ bottom).2.choose
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ e).homology_exact₃ q j (by simp [j]))
  have := HandleHomology.retractIso p hp (Subset.refl _) bottom hk j
  let a := (asIso (pushH j (inc p (range R.lo) bottom))).toLinearEquiv
  let f := ((relativeHomologyFunctor ℤ ℤ j).mapIso
    (HandleHomology.flat p (A := range R.lo) sub)).toLinearEquiv
  let Q := liftedPair p (range R.lo) (range R.lo)
  have hz : pushH j (𝟙 Q) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    intro x
    exact x.property
  unfold pushH at hz
  rw [(relativeHomologyFunctor ℤ ℤ j).map_id] at hz
  have zero (x : H Q j) : x = 0 := congrArg (fun g : H Q j ⟶ H Q j => g x) hz
  intro x
  apply (ex x).mp
  apply f.injective
  apply a.symm.injective
  exact (zero _).trans (zero _).symm


namespace Collapse

/-- In quadratic coordinates t is the height and s the product of
the squared radii. The cut between core and bottom is s = threshold. -/
def threshold (b t : ℝ) := (1 + min 0 t) * b / 2
def height (b t s : ℝ) := max (-1) (min 0 t - 2*s/b)
def product (b t s : ℝ) := b * max 0 (s - threshold b t) / (b - threshold b t)

variable {b t s : ℝ}

lemma bounds (hb : 0 < b) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ threshold b t ∧ threshold b t < b := by
  have l : -1 ≤ min 0 t := le_min (by norm_num) ht.1
  unfold threshold
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) hb.le) (by norm_num)
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (min_le_left (0 : ℝ) t) hb.le]

lemma target (hb : 0 < b) (ht : t ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) b) :
    height b t s ∈ Icc (-1 : ℝ) 0 ∧ product b t s ∈ Icc (0 : ℝ) b ∧
    (height b t s = -1 ∨ product b t s = 0) := by
  have h := (bounds hb ht).2
  have pos := sub_pos.mpr h
  refine ⟨⟨le_max_left _ _, max_le (by norm_num)
    (sub_nonpos.mpr ((min_le_left _ _).trans (div_nonneg (by linarith [hs.1]) hb.le)))⟩,
    ⟨div_nonneg (mul_nonneg hb.le (le_max_left _ _)) pos.le,?_⟩,?_⟩
  · exact (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left
      (max_le pos.le (by linarith [hs.2])) hb.le)
  rcases le_total s (threshold b t) with l|l
  · right
    simp [product,max_eq_left (sub_nonpos.mpr l)]
  left
  apply max_eq_left
  rw [sub_le_comm,le_div_iff₀ hb]
  unfold threshold at l
  linarith

lemma seam (hb : 0 < b) (ht : t ∈ Icc (-1 : ℝ) 1) :
    height b t b = -1 ∧ product b t b = b := by
  have h := sub_pos.mpr (bounds hb ht).2
  have eq : product b t b = b := by
    unfold product
    rw [max_eq_right h.le,mul_div_cancel_right₀ _ h.ne']
  exact ⟨(target hb ht ⟨hb.le,le_rfl⟩).2.2.resolve_right (by rw [eq]; exact hb.ne'),eq⟩

lemma bottom (hb : 0 < b) (hs : s ∈ Icc (0 : ℝ) b) :
    height b (-1) s = -1 ∧ product b (-1) s = s := by
  constructor
  · unfold height
    rw [min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    exact max_eq_left (sub_le_self _ (div_nonneg (by linarith [hs.1]) hb.le))
  simp [product,threshold,max_eq_right hs.1,
    mul_div_cancel_left₀ _ hb.ne']

lemma axisTarget (hb : 0 < b) (ht : t ∈ Icc (-1 : ℝ) 1) :
    height b t 0 = min 0 t ∧ product b t 0 = 0 := by
  have h := (bounds hb ht).1
  have l : -1 ≤ min 0 t := le_min (by norm_num) ht.1
  simp [height,product,max_eq_left (neg_nonpos.mpr h),max_eq_right l]

open HandleData QuadraticData Topology

variable {k j : ℕ}

def blend (u : unitInterval) (x y : ℝ) := (1-u.val)*x + u.val*y

lemma blend_mem {a c x y : ℝ} (u : unitInterval) (hx : x ∈ Icc a c) (hy : y ∈ Icc a c) :
    blend u x y ∈ Icc a c := by
  exact convex_Icc a c hx hy (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel _ _)

@[simp] lemma blend_same (u : unitInterval) (x : ℝ) : blend u x x = x := by unfold blend; ring
@[simp] lemma blend_zero (x y : ℝ) : blend 0 x y = x := by simp [blend]
@[simp] lemma blend_one (x y : ℝ) : blend 1 x y = y := by simp [blend]

lemma rad_sq (t : ℝ) (hs : 0 ≤ s) :
    radius t s ^ 2 = (Real.sqrt (t^2 + 4*s) + t)/2 := by
  apply Real.sq_sqrt
  have h := Real.sqrt_le_sqrt (show t^2 ≤ t^2+4*s by linarith)
  rw [Real.sqrt_sq_eq_abs] at h
  linarith [neg_le_abs t]

lemma rad_zero (t : ℝ) (h : t ≤ 0) : radius t 0 = 0 := by
  simp [radius,Real.sqrt_sq_eq_abs,abs_of_nonpos h]

def polar (x : V k) (a : ℝ) := a • (‖x‖⁻¹ • x)

lemma norm_polar (x : V k) (ha : 0 ≤ s) (hz : x = 0 → s = 0) : ‖polar x s‖ = s := by
  by_cases h : x = 0
  · simp [polar,hz h]
  simp [polar,norm_smul,abs_of_nonneg ha,h]

lemma continuous_polar {X : Type} [TopologicalSpace X] {g : X → V k} {a : X → ℝ}
    (hg : Continuous g) (ha : Continuous a) (nonneg : ∀ x, 0 ≤ a x)
    (zero : ∀ x, g x = 0 → a x = 0) : Continuous fun x => polar (g x) (a x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : g x = 0
  · have eq : polar (g x) (a x) = 0 := by simp [polar,h]
    rw [ContinuousAt,eq,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_polar _ (nonneg _) (zero _)]
    exact (zero x h) ▸ ha.continuousAt (x := x)
  exact ha.continuousAt.smul ((hg.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul
    hg.continuousAt)

def T (b : ℝ) (u : unitInterval) (z : Plane k j) :=
  blend u (f z) (height b (f z) (QuadraticData.r z))
def S (b : ℝ) (u : unitInterval) (z : Plane k j) :=
  blend u (QuadraticData.r z) (product b (f z) (QuadraticData.r z))

def move (b : ℝ) (u : unitInterval) (z : Plane k j) :=
  (polar z.1 (radius (-T b u z) (S b u z)),polar z.2 (radius (T b u z) (S b u z)))

lemma rmem {z : Plane k j} (h : z ∈ block k j b) :
    QuadraticData.r z ∈ Icc (0:ℝ) b :=
  ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),h.2⟩

lemma vanish₁ (hb : 0 < b) (u : unitInterval) {z : Plane k j} (h : z ∈ block k j b)
    (hx : z.1 = 0) : radius (-T b u z) (S b u z) = 0 := by
  have hr : QuadraticData.r z = 0 := by simp [QuadraticData.r,hx]
  have hf : 0 ≤ f z := by simp [f,hx,sq_nonneg]
  obtain ⟨l,m⟩ := axisTarget hb h.1
  rw [T,S,hr,l,m,blend_same,min_eq_left hf]
  apply rad_zero
  unfold blend
  nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) hf]

lemma vanish₂ (hb : 0 < b) (u : unitInterval) {z : Plane k j} (h : z ∈ block k j b)
    (hy : z.2 = 0) : radius (T b u z) (S b u z) = 0 := by
  have hr : QuadraticData.r z = 0 := by simp [QuadraticData.r,hy]
  have hf : f z ≤ 0 := by simp [f,hy,sq_nonneg]
  obtain ⟨l,m⟩ := axisTarget hb h.1
  rw [T,S,hr,l,m,blend_same,min_eq_right hf,blend_same]
  exact rad_zero _ hf

lemma move_coords (hb : 0 < b) (u : unitInterval) {z : Plane k j} (h : z ∈ block k j b) :
    f (move b u z) = T b u z ∧ QuadraticData.r (move b u z) = S b u z := by
  have hs : 0 ≤ S b u z :=
    (blend_mem u (rmem h) (target hb h.1 (rmem h)).2.1).1
  have n₁ := norm_polar z.1 (Real.sqrt_nonneg _) (vanish₁ hb u h)
  have n₂ := norm_polar z.2 (Real.sqrt_nonneg _) (vanish₂ hb u h)
  have e := Real.sq_sqrt (show 0 ≤ (T b u z)^2 + 4 * S b u z by positivity)
  change ‖(move b u z).1‖ = radius _ _ at n₁
  change ‖(move b u z).2‖ = radius _ _ at n₂
  unfold f QuadraticData.r
  rw [n₁,n₂,rad_sq _ hs,rad_sq _ hs,neg_sq]
  constructor
  · ring
  · nlinarith

lemma move_mem (hb : 0 < b) (u : unitInterval) {z : Plane k j} (h : z ∈ block k j b) :
    move b u z ∈ block k j b := by
  obtain ⟨l,m,_⟩ := target hb h.1 (rmem h)
  obtain ⟨e,g⟩ := move_coords hb u h
  exact ⟨e.symm ▸ blend_mem u h.1 ⟨l.1,l.2.trans zero_le_one⟩,
    g.symm ▸ (blend_mem u (rmem h) m).2⟩

def deform (hb : 0 < b) (p : unitInterval × block k j b) : block k j b :=
  ⟨move b p.1 p.2.val,move_mem hb _ p.2.property⟩

lemma deform_cont (hb : 0 < b) : Continuous (deform (k := k) (j := j) hb) := by
  have cu : Continuous (fun p : unitInterval × block k j b => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have cx : Continuous (fun p : unitInterval × block k j b => p.2.val.1) :=
    (continuous_subtype_val.comp continuous_snd).fst
  have cy : Continuous (fun p : unitInterval × block k j b => p.2.val.2) :=
    (continuous_subtype_val.comp continuous_snd).snd
  have cf := (cy.norm.pow 2).sub (cx.norm.pow 2)
  have cr := (cx.norm.pow 2).mul (cy.norm.pow 2)
  have cm := (continuous_const (y := (0:ℝ))).min cf
  have th := ((continuous_const (y := (1:ℝ)) |>.add cm).mul
    (continuous_const (y := b))).div_const 2
  have ct : Continuous (fun p : unitInterval × block k j b => T b p.1 p.2.val) :=
    ((continuous_const.sub cu).mul cf).add (cu.mul (continuous_const.max
      (cm.sub ((continuous_const.mul cr).div_const b))))
  have cs : Continuous (fun p : unitInterval × block k j b => S b p.1 p.2.val) :=
    ((continuous_const.sub cu).mul cr).add (cu.mul
      ((continuous_const.mul (continuous_const.max (cr.sub th))).div
        (continuous_const.sub th) (fun p => (sub_pos.mpr (bounds hb p.2.property.1).2).ne')))
  have rad {X : Type} [TopologicalSpace X] {a c : X → ℝ}
      (ha : Continuous a) (hc : Continuous c) : Continuous (fun p => radius (a p) (c p)) :=
    ((((ha.pow 2).add (continuous_const.mul hc)).sqrt.add ha).div_const 2).sqrt
  have ca := rad ct.neg cs
  have cb := rad ct cs
  exact ((continuous_polar cx ca (fun _ => Real.sqrt_nonneg _)
    (fun p => vanish₁ hb _ p.2.property)).prodMk
    (continuous_polar cy cb (fun _ => Real.sqrt_nonneg _)
      (fun p => vanish₂ hb _ p.2.property))).subtype_mk _

lemma stationary (u : unitInterval) {z : Plane k j} (ht : T b u z = f z)
    (hs : S b u z = QuadraticData.r z) : move b u z = z := by
  have x : radius (-f z) (QuadraticData.r z) = ‖z.1‖ := by
    unfold radius
    rw [neg_sq,Quadratic.discriminant]
    convert Real.sqrt_sq (norm_nonneg z.1) using 2
    unfold f
    ring
  have y : radius (f z) (QuadraticData.r z) = ‖z.2‖ := by
    unfold radius
    rw [Quadratic.discriminant]
    convert Real.sqrt_sq (norm_nonneg z.2) using 2
    unfold f
    ring
  have self {i : ℕ} (v : V i) : polar v ‖v‖ = v := by
    by_cases h : v = 0
    · simp [polar,h]
    simp [polar,smul_smul,h]
  simp [move,ht,hs,x,y,self]

lemma start (hb : 0 < b) (z : block k j b) : deform hb (0,z) = z :=
  Subtype.ext (stationary _ (by simp [T]) (by simp [S]))

lemma fixed (hb : 0 < b) (z : block k j b) (u : unitInterval)
    (h : f z.val = -1 ∨ z.val.2 = 0) : deform hb (u,z) = z := by
  apply Subtype.ext
  apply stationary
  · rcases h with h|h
    · simp [T,h,(bottom hb (rmem z.property)).1]
    have e : f z.val ≤ 0 := by simp [f,h]
    have g : QuadraticData.r z.val = 0 := by simp [QuadraticData.r,h]
    rw [T,g,(axisTarget hb z.property.1).1,min_eq_right e,blend_same]
  · rcases h with h|h
    · simp [S,h,(bottom hb (rmem z.property)).2]
    have g : QuadraticData.r z.val = 0 := by simp [QuadraticData.r,h]
    rw [S,g,(axisTarget hb z.property.1).2,blend_same]

lemma finish (hb : 0 < b) (z : block k j b) :
    f (deform hb (1,z)).val = -1 ∨ (deform hb (1,z)).val.2 = 0 := by
  obtain ⟨l,_,e⟩ := target hb z.property.1 (rmem z.property)
  rcases e with h|h
  · left
    exact (move_coords hb 1 z.property).1.trans (by simp [T,h])
  right
  change polar z.val.2 (radius (T b 1 z.val) (S b 1 z.val)) = 0
  simp only [T,S,blend_one,h,rad_zero _ l.2,polar,zero_smul]

lemma seam_move (hb : 0 < b) (z : block k j b) (u : unitInterval) (v : Rim k j)
    (hz : z.val = recover (dirs v,t,b)) :
    (deform hb (u,z)).val = recover (dirs v,blend u t (-1),b) := by
  have e : coords z.val = (dirs v,t,b) := by rw [hz,Quadratic.coords_recover v t b hb]
  have et : f z.val = t := congrArg (fun x => x.2.1) e
  have er : QuadraticData.r z.val = b := congrArg (fun x => x.2.2) e
  have ht : t ∈ Icc (-1 : ℝ) 1 := et ▸ z.property.1
  change recover ((coords z.val).1,T b u z.val,S b u z.val) = _
  rw [e,T,S,et,er,(seam hb ht).1,(seam hb ht).2,blend_same]

open SideMorse.Exchange

variable {a : ℝ} (P : Piece J a b k j)

def corePoint (x : Disk k) : block k j P.size :=
  ⟨(x.val,0),by
    have hx := x.property
    simp only [block,mem_setOf_eq,f,QuadraticData.r,norm_zero,mem_Icc]
    exact ⟨⟨by nlinarith [norm_nonneg x.val],by nlinarith⟩,by simpa using P.pos.le⟩⟩

def core (x : Disk k) := P.inner (corePoint P x)
def spine := sublevel J.h a ∪ range (core P)

lemma core_emb : IsEmbedding (core P) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (Disk k) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V k) 1
  have c : Continuous (core P) :=
    P.emb.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  exact (c.isClosedEmbedding fun _ _ h =>
    Subtype.ext (congrArg (fun z => z.val.1) (P.emb.injective h))).isEmbedding

lemma atBottom (z) : P.inner z ∈ sublevel J.h a ↔ f z.val = -1 := by
  change J.h (P.inner z) ≤ a ↔ _
  rw [P.time]
  have hp := sub_pos.mpr P.interval.2.1
  constructor
  · intro h
    have : (f z.val + 1) / 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hp
    linarith [z.property.1.1]
  intro h
  rw [h]
  simp

lemma core_wall (x : Disk k) : core P x ∈ sublevel J.h a ↔ ‖x.val‖ = 1 := by
  rw [core,atBottom]
  change ‖(0 : V j)‖^2 - ‖x.val‖^2 = -1 ↔ _
  rw [norm_zero]
  constructor
  · intro h
    nlinarith [norm_nonneg x.val]
  intro h
  rw [h]
  norm_num

lemma spine_sub : spine P ⊆ sublevel J.h b := by
  apply union_subset (sub_mono P.interval.2.1.le)
  rintro _ ⟨x,rfl⟩
  exact (innerSlab P (mem_range_self (corePoint P x))).2

lemma in_spine (z : block k j P.size) (h : f z.val = -1 ∨ z.val.2 = 0) :
    P.inner z ∈ spine P := by
  rcases h with h|h
  · exact Or.inl ((atBottom P z).mpr h)
  have low := z.property.1.1
  unfold f at low
  rw [h,norm_zero] at low
  refine Or.inr ⟨⟨z.val.1,by nlinarith [norm_nonneg z.val.1]⟩,?_⟩
  exact congrArg P.inner (Subtype.ext (Prod.ext rfl h.symm))

lemma cont_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : IsEmbedding g) {H : unitInterval × Y → Y}
    {L : unitInterval × X → Y} (hl : Continuous L)
    (e : ∀ t x, H (t,g x) = L (t,x)) :
    ContinuousOn H (Prod.snd ⁻¹' range g) := by
  have eq : (Prod.snd ⁻¹' range g : Set (unitInterval × Y)) =
      Prod.map id g '' univ := by
    ext ⟨u,y⟩
    simp [Prod.map]
  rw [eq,(IsEmbedding.id.prodMap hg).isInducing.continuousOn_image_iff,continuousOn_univ]
  exact hl.congr (fun x => (e x.1 x.2).symm)

abbrev Outer := ↥(level J.h a \ P.foot '' {p | ‖p.2.val‖ < 1}) × Icc a b

def slide (u : unitInterval) (v : Outer P) : Outer P :=
  (v.1,⟨blend u v.2.val a,blend_mem u v.2.property ⟨le_rfl,P.interval.2.1.le⟩⟩)

lemma agree (u : unitInterval) (z : block k j P.size) (v : Outer P)
    (e : P.inner z = P.outer v) :
    P.inner (deform P.pos (u,z)) = P.outer (slide P u v) := by
  obtain ⟨w,hw,hv⟩ := (P.meet z v).mp e
  apply (P.meet _ _).mpr
  refine ⟨w,?_,hv⟩
  rw [seam_move P.pos z u w hw]
  have eq : blend u (2*(v.2.val-a)/(b-a)-1) (-1) =
      2*((slide P u v).2.val-a)/(b-a)-1 := by
    simp only [slide,blend]
    ring
  rw [eq]

lemma glued :
    ∃ H : unitInterval × R.W.X → R.W.X,
      ContinuousOn H (Prod.snd ⁻¹' sublevel J.h b) ∧
      (∀ u z, H (u,P.inner z) = P.inner (deform P.pos (u,z))) ∧
      (∀ u v, H (u,P.outer v) = P.outer (slide P u v)) ∧
      ∀ u x, J.h x ≤ a → H (u,x) = x := by
  classical
  let := R.W.smooth.topologicalManifold.hausdorff
  let H (p : unitInterval × R.W.X) :=
    if h : p.2 ∈ range P.inner then P.inner (deform P.pos (p.1,h.choose))
    else if g : p.2 ∈ range P.outer then P.outer (slide P p.1 g.choose)
    else p.2
  have inn (u z) : H (u,P.inner z) = P.inner (deform P.pos (u,z)) := by
    have h : P.inner z ∈ range P.inner := mem_range_self _
    simp only [H,dite_eq_left h,P.emb.injective h.choose_spec]
  have out (u v) : H (u,P.outer v) = P.outer (slide P u v) := by
    by_cases h : P.outer v ∈ range P.inner
    · obtain ⟨z,hz⟩ := h
      rw [← hz,inn,agree P u z v hz]
    have g : P.outer v ∈ range P.outer := mem_range_self _
    simp only [H,dite_eq_right h,dite_eq_left g,P.exterior.1.injective g.choose_spec]
  have low (u x) (hx : J.h x ≤ a) : H (u,x) = x := by
    by_cases h : x ∈ range P.inner
    · obtain ⟨z,rfl⟩ := h
      rw [inn,fixed P.pos z u (Or.inl ((atBottom P z).mp hx))]
    by_cases g : x ∈ range P.outer
    · obtain ⟨v,rfl⟩ := g
      rw [P.height] at hx
      have ha := le_antisymm hx v.2.property.1
      have eq : slide P u v = v := Prod.ext rfl (Subtype.ext (by simp [slide,ha]))
      rw [out,eq]
    simp only [H,dite_eq_right h,dite_eq_right g]
  refine ⟨H,?_,inn,out,low⟩
  have c : Continuous (fun p : unitInterval × Outer P => slide P p.1 p.2) := by
    unfold slide blend
    fun_prop
  have ci := cont_range P.emb (P.emb.continuous.comp (deform_cont P.pos)) inn
  have co := cont_range P.exterior.1 (P.exterior.1.continuous.comp c) out
  have cl : ContinuousOn H (Prod.snd ⁻¹' sublevel J.h a) :=
    continuous_snd.continuousOn.congr fun p hp => low p.1 p.2 hp
  have cs := ci.union_of_isClosed co ((innerCompact P).isClosed.preimage continuous_snd)
    ((Upper.outerClosed P).preimage continuous_snd)
  rw [← preimage_union,P.cover] at cs
  apply (cl.union_of_isClosed cs
    ((isClosed_le (heightContinuous J) continuous_const).preimage continuous_snd)
    ((isClosed_Icc.preimage (heightContinuous J)).preimage continuous_snd)).mono
  intro p hp
  exact (le_total (J.h p.2) a).imp_right fun l => ⟨l,hp⟩

theorem retract : ∃ K, CoreData.Strong {x : sublevel J.h b | x.val ∈ spine P} K := by
  obtain ⟨H,c,inn,out,low⟩ := glued P
  have casesX (x : R.W.X) (hx : x ∈ sublevel J.h b) :
      J.h x ≤ a ∨ x ∈ range P.inner ∪ range P.outer := by
    rw [P.cover]
    exact (le_total (J.h x) a).imp_right fun l => ⟨l,hx⟩
  have keep (u x) (hx : x ∈ sublevel J.h b) : H (u,x) ∈ sublevel J.h b := by
    rcases casesX x hx with l|⟨z,rfl⟩|⟨v,rfl⟩
    · rwa [low u _ l]
    · rw [inn]
      exact (innerSlab P (mem_range_self _)).2
    change J.h (H _) ≤ b
    rw [out,P.height]
    exact (slide P u v).2.property.2
  let K (z : unitInterval × sublevel J.h b) : sublevel J.h b :=
    ⟨H (z.1,z.2.val),keep _ _ z.2.property⟩
  refine ⟨K,(c.comp_continuous (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)) (fun z => z.2.property)).subtype_mk _,?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    apply Subtype.ext
    change H (0,x) = x
    rcases casesX x hx with l|⟨z,rfl⟩|⟨v,rfl⟩
    · exact low _ _ l
    · rw [inn,start]
    rw [out]
    exact congrArg P.outer (Prod.ext rfl (Subtype.ext (blend_zero _ _)))
  · rintro ⟨x,hx⟩
    change H (1,x) ∈ spine P
    rcases casesX x hx with l|⟨z,rfl⟩|⟨v,rfl⟩
    · rw [low _ _ l]
      exact Or.inl l
    · rw [inn]
      exact in_spine P _ (finish P.pos z)
    rw [out]
    left
    change J.h (P.outer _) ≤ a
    rw [P.height]
    exact (blend_one _ _).le
  · rintro u ⟨x,hx⟩ h
    apply Subtype.ext
    change H (u,x) = x
    change x ∈ spine P at h
    rcases h with l|⟨y,rfl⟩
    · exact low u _ l
    unfold core
    rw [inn,fixed _ _ _ (Or.inr rfl)]

variable [ConnectedSpace E]

def pad (x : Disk k) : Handle k 0 := (x,⟨0,by simp⟩)

lemma unpad (x : Handle k 0) : pad x.1 = x := by
  exact Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _))

abbrev cellPair := liftedPair p (spine P) (sublevel J.h a)

theorem coreCopies (hp : regularCover p) :
    ∃ u : disks (deckGroup p) k ⟶ cellPair p P,
      DiskCopies.Attachment u ∧
      ∀ g x, p (u.map ⟨g,x⟩).val = core P (coord k x) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let B : Handle k 0 → R.W.X := core P ∘ Prod.fst
  have emb : IsEmbedding B := by
    have h : IsEmbedding (Prod.fst : Handle k 0 → Disk k) := by
      exact (show Function.LeftInverse pad Prod.fst from unpad).isEmbedding
        (continuous_id.prodMk continuous_const) continuous_fst
    exact (core_emb P).comp h
  obtain ⟨⟨l,cl,pl⟩,lift⟩ := LayerLift.copies hp emb
  obtain ⟨_,_,unique,_,test⟩ := lift l cl pl
  let c (g : deckGroup p) : Disk k → E := g.val ∘ l ∘ pad
  have cc (g) : Continuous (c g) := g.val.continuous.comp
    (cl.comp (continuous_id.prodMk continuous_const))
  have pc (g : deckGroup p) (x : Disk k) : p (c g x) = core P x :=
    (g.property _).trans (congrFun pl (pad x))
  have sur (y) : y ∈ fullLift p (range B) ↔ ∃ g, y ∈ range (c g) := by
    constructor
    · intro hy
      obtain ⟨g,⟨z,rfl⟩,_⟩ := unique y hy
      exact ⟨g,z.1,congrArg (g.val ∘ l) (unpad z)⟩
    rintro ⟨g,x,rfl⟩
    exact ⟨pad x,(pc g x).symm⟩
  have rangeB : range B = range (core P) :=
    subset_antisymm (range_comp_subset_range _ _) (by rintro _ ⟨x,rfl⟩; exact ⟨pad x,rfl⟩)
  have cover (y) : y ∈ fullLift p (spine P) ↔
      y ∈ fullLift p (sublevel J.h a) ∨ ∃ g, y ∈ range (c g) := by
    rw [← sur,rangeB]
    rfl
  have inj (g h x y) (e : c g x = c h y) : g = h ∧ x = y := by
    have hy := (sur _).mpr ⟨h,y,rfl⟩
    exact ⟨(unique _ hy).unique ⟨pad x,e⟩ ⟨pad y,rfl⟩,
      (core_emb P).injective ((pc g x).symm.trans ((congrArg p e).trans (pc h y)))⟩
  have wall (g x) : c g x ∈ fullLift p (sublevel J.h a) ↔ ‖x.val‖ = 1 := by
    change p (c g x) ∈ sublevel J.h a ↔ _
    rw [pc,core_wall]
  have cp := (P202.Topology.covering_to_library hp.1).continuous
  have closed (a : ℝ) : IsClosed (fullLift p (sublevel J.h a)) :=
    (isClosed_le (heightContinuous J) continuous_const).preimage cp
  suffices ∃ u : disks (deckGroup p) k ⟶ cellPair p P, DiskCopies.Attachment u ∧
      ∀ g x, (u.map ⟨g,x⟩).val = c g (coord k x) by
    obtain ⟨u,hu,e⟩ := this
    exact ⟨u,hu,fun g x => (congrArg p (e g x)).trans (pc g _)⟩
  apply makeAttachment subset_union_left (spine_sub P) c cc inj wall cover
  intro U hu
  constructor
  · rintro ⟨V,hV,rfl⟩
    have h := hV.inter (closed b)
    exact ⟨⟨_,h,rfl⟩,fun i => h.preimage (cc i)⟩
  rintro ⟨⟨V,hV,e⟩,hi⟩
  have clB : IsClosed (U ∩ fullLift p (range B)) := by
    apply (test _ inter_subset_right).mpr
    intro g
    have eq : (g.val ∘ l) ⁻¹' (U ∩ fullLift p (range B)) = Prod.fst ⁻¹' (c g ⁻¹' U) := by
      ext z
      have hh : c g z.1 = (g.val ∘ l) z := congrArg (g.val ∘ l) (unpad z)
      change (g.val ∘ l) z ∈ U ∩ fullLift p (range B) ↔ c g z.1 ∈ U
      rw [← hh]
      exact and_iff_left ((sur _).mpr ⟨g,_,rfl⟩)
    rw [eq]
    exact (hi g).preimage continuous_fst
  have eq : U = U ∩ fullLift p (sublevel J.h a) ∪ U ∩ fullLift p (range B) := by
    rw [← inter_union_distrib_left,rangeB]
    exact (inter_eq_left.mpr hu).symm
  have clU : IsClosed U := by rw [eq,e]; exact (hV.inter (closed a)).union clB
  exact ⟨U,clU,(inter_eq_left.mpr (hu.trans (preimage_mono (spine_sub P)))).symm⟩

lemma spineIso (hp : regularCover p) (i : ℤ) :
    IsIso (pushH i (inc p (sublevel J.h a) (spine_sub P))) :=
  HandleHomology.retractIso p hp subset_union_left (spine_sub P) (retract P).choose_spec i

include P in
theorem concentrated (hp : regularCover p) (i : ℤ) (ne : i ≠ k) :
    Subsingleton (H (liftedPair p (sublevel J.h b) (sublevel J.h a)) i) := by
  obtain ⟨u,hu,_⟩ := coreCopies p P hp
  have zero := (DiskCopies.copies _ _ _ u hu).2.1 i ne
  have := spineIso p P hp i
  let e := (asIso (pushH i (inc p (sublevel J.h a) (spine_sub P)))).toLinearEquiv
  exact ⟨fun _ _ => e.symm.injective (zero.elim _ _)⟩

theorem highPieces (hp : regularCover p) (q : ℕ) : HighPieces J p q := by
  intro k j a b hk P
  exact concentrated p P hp _ (by omega)

lemma core_rim (v : (diskPair k).sub) :
    core P (coord k v.val) = TestSphere.axis P.foot ⟨v.val.val,v.property⟩ := by
  obtain ⟨z,hz,e⟩ := P.low (⟨v.val.val,v.property⟩,Crossing.disk 0)
  unfold TestSphere.axis core
  rw [← e]
  apply congrArg P.inner
  apply Subtype.ext
  rw [hz]
  simp [QuadraticData.bottom,Surgery.CrossingProof.disk_zero,corePoint,coord]

lemma span_one {X Y : ModuleCat ℤ} (u : X ⟶ Y) (G : AddSubgroup Y) {z : X}
    (hz : IsGenerator ℤ z) (h : u z ∈ G) (x : X) : u x ∈ G := by
  obtain ⟨n,rfl⟩ := hz.2 x
  have eq : u (n • z) = n • u z := map_zsmul u.hom n z
  have he := int_smul_eq_zsmul (inferInstance : Module ℤ X) n z
  exact (congrArg u he).trans eq |>.symm ▸ G.zsmul_mem h n

theorem generate (hp : regularCover p)
    (G : AddSubgroup (H (liftedPair p (sublevel J.h b) (sublevel J.h a)) k))
    (mem : ∀ u : diskPair k ⟶ liftedPair p (sublevel J.h b) (sublevel J.h a),
      (∀ v : (diskPair k).sub, p (u.map v.val).val =
        TestSphere.axis P.foot ⟨v.val.val,v.property⟩) →
      ∀ w : H (diskPair k) k, IsGenerator ℤ w → pushH k u w ∈ G) :
    G = ⊤ := by
  obtain ⟨u,hu,eu⟩ := coreCopies p P hp
  obtain ⟨e,he⟩ := (DiskCopies.copies _ _ _ u hu).1 k
  let i := inc p (sublevel J.h a) (spine_sub P)
  have := spineIso p P hp k
  let b := (asIso (pushH k i)).toLinearEquiv
  obtain ⟨L⟩ := (P202.SpheresDisks.diskHomology ℤ ℤ k k).1 rfl
  have gen : IsGenerator ℤ (L.symm 1) := by
    apply DiskCopies.pullGenerator L
    simp [IsGenerator]
    exact Function.bijective_id
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := (e.trans b).surjective x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact G.zero_mem
  | add _ _ h l => rw [map_add]; exact G.add_mem (h (AddSubgroup.mem_top _)) (l (AddSubgroup.mem_top _))
  | single g w =>
    rw [LinearEquiv.trans_apply,he]
    change pushH k i _ ∈ G
    rw [Incidence.pushTwice]
    exact span_one _ G gen (mem _ (fun v => (eu g v.val).trans (core_rim P v)) _ gen) w

end Collapse

theorem middle_surjective [SimplyConnectedSpace E] (hp : regularCover p)
    (van : LayerRemoval.Vanishes R q) :
    Function.Surjective (middleBoundary p W) :=
  middle_onto p W hp van (Collapse.highPieces p hp q)

namespace Boundary
open Incidence P202Specs.SingularChains P202Specs.CompactOrientation

def sphereIso (q : ℕ) : supportedPair (Surface q) univ ≅ SpherePair q where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,
    fun x hx => (hx (mem_univ x)).elim⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨⟨x.val,by simpa using x.property.le⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ hx => False.elim hx⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

lemma generator (hq : 1 ≤ q) (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (q+1))))
    (w : H (diskPair (q+1)) (↑(q+1 : ℕ))) (hw : IsGenerator ℤ w) :
    IsGenerator ℤ (absoluteToSupported ℤ (Surface q) q
      (connecting e (↑(q+1 : ℕ)) q (by simp) w)) := by
  let Q := diskPair (q+1)
  let : Nonempty Q.space := ⟨⟨0,by simp⟩⟩
  let : ContractibleSpace Q.space := Singular.diskContractible _
  have hz (n : ℕ) (hn : 0 < n) : Limits.IsZero (homology ℤ ℤ Q.space n) :=
    (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ Q.space n hn).isZero_iff.mp
      (P202.PrismHomotopy.contractible ℤ ℤ Q.space n)
  let δ := connecting e (↑(q+1 : ℕ)) q (by simp)
  have : IsIso δ := (shortExact_of_degreewise_shortExact _ e).isIso_δ
    (↑(q+1 : ℕ)) q (by simp) (hz _ (by omega)) (hz _ hq)
  let D := supportedPair (Surface q) univ
  let : IsEmpty D.sub := ⟨fun x => x.property (mem_univ _)⟩
  let a := (P202.LocalOrientation.emptySubspaceHomologyIso ℤ D q).toLinearEquiv
  exact DiskCopies.pullGenerator a.symm _ (DiskCopies.pullGenerator
    (asIso δ).toLinearEquiv.symm w hw)

def rimMap (u : diskPair (q+1) ⟶ liftedPair p univ (Lower W)) :
    supportedPair (Surface q) univ ⟶ liftedPair p (Lower W) (range R.lo) :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(u.map x.val).val,u.mapsTo x.property⟩,
    (continuous_subtype_val.comp (u.map.hom.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
    fun x hx => (hx (mem_univ _)).elim⟩

lemma delta_rim (hq : 1 ≤ q) (u : diskPair (q+1) ⟶ liftedPair p univ (Lower W))
    (w : H (diskPair (q+1)) (↑(q+1 : ℕ))) (hw : IsGenerator ℤ w) :
    ∃ z : H (supportedPair (Surface q) univ) q, IsGenerator ℤ z ∧
      delta p W (pushH (↑(q+1 : ℕ)) u w) = pushH q (rimMap p W u) z := by
  let A := stageSet p univ (range R.lo)
  let V := stageSet p univ (Lower W)
  have sub : A ⊆ V := fun _ hx => incoming_subset W hx
  obtain ⟨e,he⟩ := HandleBoundary.attaching sub (exactLower p W) _ u
  refine ⟨_,generator hq e w hw,?_⟩
  let i : ℤ := ↑(q+1 : ℕ)
  let f := (HandleHomology.flat p (A := range R.lo) (subset_univ (Lower W))).hom
  have eq := he i q (by simp [i])
  unfold delta
  rw [pushAbsolute,ModuleCat.comp_apply]
  change pushH q f ((homologyMap (relativeMap HandleBoundary.K u) i ≫
    connecting (exactLower p W) i q _) w) = _
  rw [eq,ModuleCat.comp_apply]
  change homologyMap (relativeMap HandleBoundary.K f) _
    (homologyMap (HandleBoundary.K.map u.restrict ≫ projection HandleBoundary.K
      (subspacePair A V)) q (connecting e i q (by simp [i]) w)) = _
  rw [← ModuleCat.comp_apply,← homologyMap_comp,Category.assoc,projection_map,
    ← Category.assoc,← HandleBoundary.K.map_comp]
  rfl

abbrev Stage (J : Height R) (p : E → R.W.X) (a b : ℝ) :=
  liftedPair p (sublevel J.h b) (sublevel J.h a)

def RimOver {a b : ℝ} {k j : ℕ} (T : Sheet R k j)
    (u : diskPair k ⟶ Stage J p a b) : Prop :=
  ∀ v : (diskPair k).sub, p (u.map v.val).val = axis T ⟨v.val.val,v.property⟩

lemma image_axis (hq : 1 ≤ q) {D : Set R.W.X} (outside : Outside W ⊆ D)
    (bottom : range R.lo ⊆ D) {T : Sheet R (q+1) (r+1)} (hT : T ∈ W.nextFeet)
    (u : diskPair (q+1) ⟶ Stage J p W.b W.c) (hu : RimOver p T u)
    (w : H (diskPair (q+1)) (↑(q+1 : ℕ))) (hw : IsGenerator ℤ w) :
    ∃ y ∈ axes p W, pushH q (cutIn p W outside) y =
      pushH q (relax p W bottom) (middleBoundary p W (pushH (↑(q+1 : ℕ)) u w)) := by
  let i := inc p (Lower W) (subset_univ (Middle W))
  obtain ⟨z,hz,e⟩ := delta_rim p W hq (u ≫ i) w hw
  have lift (x : Surface q) : (u.map x.val).val ∈ fullLift p (Cut W) := by
    change p (u.map x.val).val ∈ Cut W
    rw [hu x]
    exact (layerMarkings W.high).1 T hT |>.2.1 (mem_range_self _)
  let g : supportedPair (Surface q) univ ⟶ LevelPair p W :=
    ⟨TopCat.ofHom ⟨fun x => ⟨(u.map x.val).val,lift x⟩,
      (continuous_subtype_val.comp (u.map.hom.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
      fun x hx => (hx (mem_univ _)).elim⟩
  refine ⟨pushH q g z,⟨T,hT,(sphereIso q).inv ≫ g,pushH q (sphereIso q).hom z,
    ?_,?_,?_⟩,?_⟩
  · exact DiskCopies.pullGenerator
      ((relativeHomologyFunctor ℤ ℤ q).mapIso (sphereIso q)).toLinearEquiv.symm z hz
  · intro v
    exact hu ((sphereIso q).inv.map v)
  · rw [pushTwice,Iso.hom_inv_id_assoc]
  change _ = pushH q (relax p W bottom)
    (delta p W (pushH (↑(q+1 : ℕ)) i (pushH (↑(q+1 : ℕ)) u w)))
  rw [pushTwice u,e,pushTwice,pushTwice]
  rfl

variable {a b c : ℝ} {k j n : ℕ} {A : Set (Sheet R k j)} {B : Set (Sheet R j k)} {g : Rel R}

def forget (J : Height R) (p : E → R.W.X) (c : ℝ) (h : a ≤ b) :
    Stage J p a c ⟶ Stage J p b c := ⟨𝟙 _,fun _ hx => sub_mono h hx⟩

lemma exactStages (ab : a ≤ b) (bc : b ≤ c) (i : ℤ) :
    Function.Exact (pushH i (inc p (sublevel J.h a) (sub_mono (J := J) bc)))
      (pushH i (forget J p c ab)) := by
  let e : DegreewiseShortExact (liftedSequence p (sublevel J.h c) (sub_mono (J := J) ab)) :=
    (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ _).2.choose
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ e).homology_exact₂ i)
  intro x
  refine (ex x).trans ?_
  let f := HandleHomology.flat p (A := sublevel J.h a) (sub_mono (J := J) bc)
  let d := inc p (sublevel J.h a) (sub_mono (J := J) bc)
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨pushH i f.hom y,pushTwice f.hom d y⟩
  rintro ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := ((relativeHomologyFunctor ℤ ℤ i).mapIso f).toLinearEquiv.surjective y
  exact ⟨z,(pushTwice f.hom d z).symm⟩

open P202.Cellular

def mark (z : Sphere k) : HandleData.Sphere k :=
  ⟨z.val,by simpa only [Metric.mem_sphere,dist_zero_right] using z.property⟩

def rim (z : Sphere k) : (diskPair k).sub := ⟨boundaryInclusion k z,(mark z).property⟩
def unmark (z : (diskPair k).sub) : Sphere k :=
  ⟨z.val.val,by simpa only [Metric.mem_sphere,dist_zero_right] using
    (show ‖z.val.val‖ = 1 from z.property)⟩

lemma pushBack (hp : regularCover p) (ab : a ≤ b) (bc : b ≤ c)
    {T U : Sheet R k j} (u : diskPair k ⟶ Stage J p b c) (hu : RimOver p U u)
    (H : C(unitInterval × Sphere k,R.W.X))
    (h0 : ∀ z, H (0,z) = axis U (mark z)) (h1 : ∀ z, H (1,z) = axis T (mark z))
    (le : ∀ x, J.h (H x) ≤ b) (low : ∀ z, J.h (axis T z) = a) :
    ∃ v : diskPair k ⟶ Stage J p a c, RimOver p T v ∧
      pushH k (v ≫ forget J p c ab) = pushH k u := by
  let cov := P202.Topology.covering_to_library hp.1
  let f : C(Sphere k,E) := ⟨fun z => (u.map (boundaryInclusion k z)).val,
    continuous_subtype_val.comp (u.map.hom.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have start (z) : H (0,z) = p (f z) := (h0 z).trans (hu (rim z)).symm
  let L := cov.liftHomotopy H f start
  have proj (t z) : p (L (t,z)) = H (t,z) := congrFun (cov.liftHomotopy_lifts H f start) (t,z)
  have mem (t z) : L (t,z) ∈ fullLift p (sublevel J.h b) :=
    (congrArg J.h (proj t z)).trans_le (le _)
  let side : C(Sphere k × unitInterval,fullLift p (sublevel J.h c)) :=
    ⟨fun x => ⟨L x.swap,sub_mono (J := J) bc (mem _ _)⟩,
      (L.continuous.comp continuous_swap).subtype_mk _⟩
  obtain ⟨F,F0,Fs⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension k
    u.map.hom side (fun z => Subtype.ext (cov.liftHomotopy_zero H f start z))
  have endProj (z : (diskPair k).sub) :
      p (F (z.val,1)).val = axis T ⟨z.val.val,z.property⟩ := by
    change p (F (boundaryInclusion k (unmark z),1)).val = _
    rw [Fs]
    exact (proj 1 _).trans (h1 _)
  let v : diskPair k ⟶ Stage J p a c :=
    ⟨TopCat.ofHom ⟨fun x => F (x,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩,by
      intro x hx
      exact ((congrArg J.h (endProj ⟨x,hx⟩)).trans (low _)).le⟩
  refine ⟨v,endProj,?_⟩
  let motion : P202Specs.PrismHomotopy.PairHomotopy u (v ≫ forget J p c ab) :=
    ⟨⟨⟨fun x => F x.swap,F.continuous.comp continuous_swap⟩,F0,fun _ => rfl⟩,by
      intro t z
      change (F (boundaryInclusion k (unmark z),t)).val ∈ fullLift p (sublevel J.h b)
      rw [Fs]
      exact mem _ _⟩
  exact (Singular.relativeHomology_conditional ℤ ℤ motion k).1.symm

lemma transport (hp : regularCover p) (L : Layer J k j a b n g A B)
    (bc : b ≤ c) {T U : Sheet R k j} (along : Through g T U)
    (u : diskPair k ⟶ Stage J p b c) (hu : RimOver p U u) :
    ∃ v : diskPair k ⟶ Stage J p a c, RimOver p T v ∧
      pushH k (v ≫ forget J p c (layerLe L)) = pushH k u := by
  induction L generalizing T U with
  | empty =>
    have eq : T = U := funext fun x => (along x).2
    subst T
    exact ⟨u,hu,rfl⟩
  | @one a b P =>
    have h (z : Sphere k) : ∃ w : Collapse.Outer P,
        w.1.val = axis T (mark z) ∧ w.2.val = b ∧ P.outer w = axis U (mark z) :=
      (along (mark z,Crossing.disk 0)).2.2
    choose w hw using h
    have cw : Continuous w := by
      apply P.exterior.1.continuous_iff.mpr
      have eq : P.outer ∘ w = fun z => p (u.map (boundaryInclusion k z)).val :=
        funext fun z => (hw z).2.2.trans (hu (rim z)).symm
      rw [eq]
      exact (P202.Topology.covering_to_library hp.1).continuous.comp
        (continuous_subtype_val.comp (u.map.hom.continuous.comp
          (continuous_subtype_val.subtype_mk _)))
    let H : C(unitInterval × Sphere k,R.W.X) :=
      ⟨fun x => P.outer (Collapse.slide P x.1 (w x.2)),by
        apply P.exterior.1.continuous.comp
        unfold Collapse.slide Collapse.blend
        fun_prop⟩
    apply pushBack p hp P.interval.2.1.le bc u hu H
    · intro z
      have eq : Collapse.slide P 0 (w z) = w z :=
        Prod.ext rfl (Subtype.ext (Collapse.blend_zero _ _))
      exact (congrArg P.outer eq).trans (hw z).2.2
    · intro z
      exact (P.start (Collapse.slide P 1 (w z)) (Collapse.blend_one _ _)).trans (hw z).1
    · intro x
      exact (P.height _).trans_le (Collapse.slide P x.1 (w x.2)).2.property.2
    · intro z
      exact (layerLevels (.one P) _ _ (along (z,Crossing.disk 0))).1
  | join L R _ l r =>
    unfold Through at along
    choose y hy using along
    obtain ⟨v,hv,ev⟩ := r bc (T := y) (fun x => (hy x).2) u hu
    obtain ⟨s,hs,es⟩ := l ((layerLe R).trans bc) (T := T) (fun x => (hy x).1) v hv
    refine ⟨s,hs,?_⟩
    rw [← ev]
    unfold pushH at es ⊢
    conv_rhs => rw [CategoryTheory.Functor.map_comp,← es,← CategoryTheory.Functor.map_comp]
    rfl

lemma generateLayer [ConnectedSpace E] (hp : regularCover p)
    (L : Layer J k j a b n g A B) (G : AddSubgroup (H (Stage J p a b) k))
    (mem : ∀ T ∈ A, ∀ u : diskPair k ⟶ Stage J p a b, RimOver p T u →
      ∀ w : H (diskPair k) k, IsGenerator ℤ w → pushH k u w ∈ G) :
    G = ⊤ := by
  induction L with
  | empty a =>
    let Q := Stage J p a a
    have hz : pushH k (𝟙 Q) = 0 := by
      apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
      intro x
      exact x.property
    unfold pushH at hz
    rw [(relativeHomologyFunctor ℤ ℤ (k : ℤ)).map_id] at hz
    apply top_unique
    intro x _
    have z : x = 0 := congrArg (fun f : H Q k ⟶ H Q k => f x) hz
    rw [z]
    exact G.zero_mem
  | one P => exact Collapse.generate p P hp G (mem _ (mem_singleton _))
  | @join a b c n m g h A B D E' L U apart l t =>
    let i := inc p (sublevel J.h a) (sub_mono (J := J) (layerLe U))
    let d := forget J p c (layerLe L)
    let f := (pushH k i).hom.toAddMonoidHom
    let r := (pushH k d).hom.toAddMonoidHom
    have left : G.comap f = ⊤ := by
      apply l
      intro T hT u hu w hw
      change pushH k i (pushH k u w) ∈ G
      rw [pushTwice]
      exact mem T (.inl hT) _ hu w hw
    have right : G.map r = ⊤ := by
      apply t
      intro T hT u hu w hw
      have pull (x) : ∃ y, g y (T x) :=
        (apart _ (footOutside U T hT x).1).resolve_right (footOutside U T hT x).2
      choose S hs using pull
      obtain ⟨v,hv,eq⟩ := transport p hp L (layerLe U) (T := S) hs u hu
      refine ⟨_,mem S (.inr ⟨T,hT,hs⟩) v hv w hw,?_⟩
      change pushH k d (pushH k v w) = _
      rw [pushTwice,eq]
    apply top_unique
    intro x _
    have hx : r x ∈ G.map r := by rw [right]; exact AddSubgroup.mem_top _
    obtain ⟨y,hy,ey⟩ := hx
    change H (Stage J p a c) k at y
    have hxy : r (x-y) = 0 := by rw [map_sub,ey,sub_self]
    obtain ⟨z,ez⟩ := (exactStages p (J := J) (layerLe L) (layerLe U) k (x-y)).mp hxy
    have hz : z ∈ G.comap f := by rw [left]; exact AddSubgroup.mem_top _
    have diff : x-y ∈ G := ez ▸ (show pushH k i z ∈ G from hz)
    exact (sub_add_cancel x y) ▸ G.add_mem diff hy

end Boundary

/-- Only the lower-layer comparison remains. The upper and later layers
are computed from the marked pieces, including empty layers. -/
theorem row_of_lower [SimplyConnectedSpace E] (hp : regularCover p)
    (hq : 1 ≤ q) (van : LayerRemoval.Vanishes R q)
    {D : Set R.W.X} (outside : Outside W ⊆ D) (bottom : range R.lo ⊆ D)
    (inject : Function.Injective (pushH q (cutIn p W outside)))
    (onto : Function.Surjective (pushH q (relax p W bottom)))
    {F : Sheet R (r+2) q} (hF : F ∈ W.faces) : Row p W F := by
  let S : Set (MiddleGroup p W) := {x | ∃ y ∈ axes p W,
    pushH q (cutIn p W outside) y = pushH q (relax p W bottom) (middleBoundary p W x)}
  refine row_of_comparison p W hp van (Collapse.highPieces p hp q)
    outside bottom inject onto S ?_ (fun _ hx => hx) hF
  apply Boundary.generateLayer p hp W.high
  intro T hT u hu z hz
  exact AddSubgroup.subset_closure (Boundary.image_axis p W hq outside bottom hT u hu z hz)

namespace Deleted
open HandleData QuadraticData SideMorse.Exchange Topology
open private JointTopology.LayerRetract.combine from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

variable {a b : ℝ} {k j : ℕ}
variable (P : Piece J a b k j) (D : Set R.W.X)

/-- Extend the retained part of the old sublevel across a piece. In the
block omit the cocore, and in the cylinder keep exactly the old columns. -/
def extend : Set R.W.X := D ∪ P.inner '' {z | z.val.1 ≠ 0} ∪
  P.outer '' {v | v.1.val ∈ D}

def thin := D ∪ Collapse.core P '' {x | x.val ≠ 0}

lemma thin_sub : thin P D ⊆ extend P D := by
  rintro x (hx|⟨y,hy,rfl⟩)
  · exact .inl (.inl hx)
  exact .inl (.inr ⟨Collapse.corePoint P y,hy,rfl⟩)

lemma extend_sub (hd : D ⊆ sublevel J.h a) : extend P D ⊆ sublevel J.h b := by
  rintro x ((hx|⟨z,_,rfl⟩)|⟨v,_,rfl⟩)
  · exact sub_mono P.interval.2.1.le (hd hx)
  · exact (innerSlab P (mem_range_self z)).2
  exact (P.height v).trans_le v.2.property.2

lemma stays_off (u : unitInterval) (z : block k j P.size) (hx : z.val.1 ≠ 0) :
    (Collapse.deform P.pos (u,z)).val.1 ≠ 0 := by
  by_cases hy : z.val.2 = 0
  · rw [Collapse.fixed P.pos z u (.inr hy)]
    exact hx
  have hr : 0 < QuadraticData.r z.val :=
    mul_pos (pow_pos (norm_pos_iff.mpr hx) _) (pow_pos (norm_pos_iff.mpr hy) _)
  obtain ⟨ht,hs⟩ := Collapse.move_coords P.pos u z.property
  have bound := (Collapse.target P.pos z.property.1 (Collapse.rmem z.property)).2.1.1
  change (Collapse.move P.size u z.val).1 ≠ 0
  intro h
  have hz : Collapse.S P.size u z.val = 0 := by
    rw [← hs]
    simp [QuadraticData.r,h]
  have one : u = 1 := by
    apply Subtype.ext
    change u.val = 1
    by_contra ne
    have pos := mul_pos (sub_pos.mpr (lt_of_le_of_ne u.property.2 ne)) hr
    unfold Collapse.S Collapse.blend at hz
    linarith [mul_nonneg u.property.1 bound]
  subst u
  have neg : Collapse.T P.size 1 z.val < 0 := by
    rw [Collapse.T,Collapse.blend_one,Collapse.height]
    refine max_lt (by norm_num) (sub_neg.mpr ?_)
    exact (min_le_left _ _).trans_lt (div_pos (mul_pos (by norm_num) hr) P.pos)
  rw [← ht,f,h,norm_zero] at neg
  nlinarith

lemma on_foot (foot : range P.foot ⊆ D) (z : block k j P.size) (hz : f z.val = -1) :
    P.inner z ∈ D := by
  have low := (Collapse.atBottom P z).mpr hz
  have high := (innerSlab P (mem_range_self z)).1
  exact foot (bottomFace P (le_antisymm low high) (mem_range_self _))

def Retracts {X : Type} [TopologicalSpace X] (S A : Set X) : Prop :=
  A ⊆ S ∧ ∃ K, CoreData.Strong {x : S | x.val ∈ A} K

lemma Retracts.trans {X : Type} [TopologicalSpace X] {S A B : Set X}
    (h : Retracts S A) (g : Retracts A B) : Retracts S B := by
  let i : A → S := Set.inclusion h.1
  have hi : IsEmbedding i := IsEmbedding.inclusion _
  have eq : range i = {x : S | x.val ∈ A} :=
    Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨_,hx⟩,rfl⟩⟩
  have e : i '' {x : A | x.val ∈ B} = {x : S | x.val ∈ B} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    intro hx
    exact ⟨⟨x.val,g.1 hx⟩,hx,rfl⟩
  refine ⟨g.1.trans h.1,?_⟩
  rw [← e]
  have ha : CoreData.Strong (range i) h.2.choose := by rw [eq]; exact h.2.choose_spec
  exact JointTopology.LayerRetract.combine hi ha g.2.choose_spec

theorem onto_thin (hd : D ⊆ sublevel J.h a) (foot : range P.foot ⊆ D) :
    Retracts (extend P D) (thin P D) := by
  obtain ⟨H,c,inn,out,low⟩ := Collapse.glued P
  have keep (u x) (hx : x ∈ extend P D) : H (u,x) ∈ extend P D := by
    rcases hx with ((hx|⟨z,hz,rfl⟩)|⟨v,hv,rfl⟩)
    · rw [low u _ (hd hx)]
      exact .inl (.inl hx)
    · rw [inn]
      exact .inl (.inr ⟨_,stays_off P u z hz,rfl⟩)
    rw [out]
    exact .inr ⟨Collapse.slide P u v,hv,rfl⟩
  let K (p : unitInterval × extend P D) : extend P D :=
    ⟨H (p.1,p.2.val),keep _ _ p.2.property⟩
  refine ⟨thin_sub P D,K,(c.comp_continuous (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)) (fun z => extend_sub P D hd z.2.property)).subtype_mk _,
    ?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    apply Subtype.ext
    change H (0,x) = x
    rcases hx with ((hx|⟨z,_,rfl⟩)|⟨v,_,rfl⟩)
    · exact low _ _ (hd hx)
    · rw [inn,Collapse.start]
    rw [out]
    exact congrArg P.outer (Prod.ext rfl (Subtype.ext (Collapse.blend_zero _ _)))
  · rintro ⟨x,hx⟩
    change H (1,x) ∈ thin P D
    rcases hx with ((hx|⟨z,hz,rfl⟩)|⟨v,hv,rfl⟩)
    · rw [low _ _ (hd hx)]
      exact .inl hx
    · rw [inn]
      rcases Collapse.finish P.pos z with h|h
      · exact .inl (on_foot P D foot _ h)
      let w := Collapse.deform P.pos (1,z)
      have hl := w.property.1.1
      change w.val.2 = 0 at h
      unfold f at hl
      rw [h,norm_zero] at hl
      refine .inr ⟨⟨w.val.1,by nlinarith [norm_nonneg w.val.1]⟩,stays_off P 1 z hz,?_⟩
      exact congrArg P.inner (Subtype.ext (Prod.ext rfl h.symm))
    rw [out,P.start _ (Collapse.blend_one _ _)]
    exact .inl hv
  · rintro u ⟨x,hx⟩ h
    apply Subtype.ext
    change H (u,x) = x
    change x ∈ thin P D at h
    rcases h with h|⟨y,_,rfl⟩
    · exact low u _ (hd h)
    unfold Collapse.core
    rw [inn,Collapse.fixed _ _ _ (Or.inr rfl)]

abbrev Punct (k : ℕ) := {x : Disk k // x.val ≠ 0}

def stretch (u : unitInterval) (x : Punct k) : Punct k := by
  let t := Collapse.blend u 1 ‖x.val.val‖⁻¹
  have pos : 0 < ‖x.val.val‖ := norm_pos_iff.mpr x.property
  have ht : 0 < t := by
    unfold t Collapse.blend
    rcases u.property.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u.property.2) zero_le_one)
      (mul_pos h (inv_pos.mpr pos))
  refine ⟨⟨t • x.val.val,?_⟩,smul_ne_zero ht.ne' x.property⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  unfold t Collapse.blend
  rw [add_mul,mul_assoc u.val,inv_mul_cancel₀ pos.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr x.val.property)]

lemma stretch_end (x : Punct k) : ‖(stretch 1 x).val.val‖ = 1 := by
  change ‖Collapse.blend 1 1 ‖x.val.val‖⁻¹ • x.val.val‖ = 1
  simp [norm_smul,x.property]

lemma stretch_fix (u : unitInterval) (x : Punct k) (h : ‖x.val.val‖ = 1) :
    stretch u x = x := by
  apply Subtype.ext
  apply Subtype.ext
  change Collapse.blend u 1 ‖x.val.val‖⁻¹ • x.val.val = _
  rw [h,inv_one,Collapse.blend_same,one_smul]

lemma stretch_cont : Continuous (fun p : unitInterval × Punct k => stretch p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have cx : Continuous (fun p : unitInterval × Punct k => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have ct : Continuous (fun p : unitInterval × Punct k => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub ct).mul continuous_const).add
    (ct.mul (cx.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.2.property))).smul cx

lemma rim_mem (foot : range P.foot ⊆ D) (x : Disk k) (h : ‖x.val‖ = 1) :
    Collapse.core P x ∈ D :=
  on_foot P D foot _ ((Collapse.atBottom P _).mp ((Collapse.core_wall P x).mpr h))

lemma thin_retract (hd : D ⊆ sublevel J.h a) (foot : range P.foot ⊆ D) :
    Retracts (thin P D) D := by
  classical
  let := R.W.smooth.topologicalManifold.hausdorff
  let e : Punct k → R.W.X := Collapse.core P ∘ Subtype.val
  have emb : IsEmbedding e := (Collapse.core_emb P).comp IsEmbedding.subtypeVal
  have inThin (z) : e z ∈ thin P D := Or.inr ⟨z.val,z.property,rfl⟩
  let H (p : unitInterval × thin P D) : R.W.X :=
    if h : p.2.val ∈ range e then e (stretch p.1 h.choose) else p.2.val
  have atCore (t : unitInterval) (x : thin P D) (z) (hz : e z = x.val) :
      H (t,x) = e (stretch t z) := by
    have h : x.val ∈ range e := ⟨z,hz⟩
    simp only [H,dite_eq_left h,emb.injective (h.choose_spec.trans hz.symm)]
  have atOld (t : unitInterval) (x : thin P D) (hx : x.val ∈ sublevel J.h a) :
      H (t,x) = x.val := by
    by_cases h : x.val ∈ range e
    · obtain ⟨z,hz⟩ := h
      rw [atCore t x z hz,stretch_fix t z ((Collapse.core_wall P _).mp (show e z ∈ sublevel J.h a by rw [hz]; exact hx))]
      exact hz
    simp only [H,dite_eq_right h]
  have casesX (x : thin P D) : x.val ∈ D ∨ x.val ∈ range e := by
    rcases x.property with h|⟨z,hz,h⟩
    · exact .inl h
    exact .inr ⟨⟨z,hz⟩,h⟩
  have keep (x) : H x ∈ thin P D := by
    unfold H
    split
    · exact inThin _
    exact x.2.property
  refine ⟨subset_union_left,fun p => ⟨H p,keep p⟩,Continuous.subtype_mk ?_ _,?_,?_,?_⟩
  · let X := unitInterval × thin P D
    let v (x : X) := x.2.val
    have cv : Continuous v := continuous_subtype_val.comp continuous_snd
    let A := v ⁻¹' sublevel J.h a
    let B := v ⁻¹' range (Collapse.core P)
    have ca : IsClosed A := (isClosed_le (heightContinuous J) continuous_const).preimage cv
    let := Quadratic.diskCompact k
    have cb : IsClosed B :=
      (isCompact_range (Collapse.core_emb P).continuous).isClosed.preimage cv
    have ha : ContinuousOn H A := cv.continuousOn.congr (fun x hx => atOld _ _ hx)
    have has (x : B) : ∃ z, e z = v x.val := by
      obtain ⟨y,hy⟩ := x.property
      rcases casesX x.val.2 with l|l
      · have nr := (Collapse.core_wall P y).mp (hy.symm ▸ hd l)
        have ne : y.val ≠ 0 := by intro h; simp [h] at nr
        exact ⟨⟨y,ne⟩,hy⟩
      exact l
    choose z hz using has
    have cz : Continuous z := emb.continuous_iff.mpr (by
      rw [show e ∘ z = v ∘ Subtype.val from funext hz]
      exact cv.comp continuous_subtype_val)
    have hb : ContinuousOn H B := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (emb.continuous.comp (stretch_cont.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk cz))).congr
          (fun x => (atCore _ _ _ (hz x)).symm)
    apply continuousOn_univ.mp
    apply (ha.union_of_isClosed hb ca cb).mono
    intro x _
    rcases casesX x.2 with l|⟨z,hz⟩
    · exact .inl (hd l)
    exact .inr ⟨z.val,hz⟩
  · intro x
    apply Subtype.ext
    change H (0,x) = x.val
    rcases casesX x with h|⟨z,hz⟩
    · exact atOld _ _ (hd h)
    have eq : stretch 0 z = z := Subtype.ext (Subtype.ext (by
      change Collapse.blend 0 1 ‖z.val.val‖⁻¹ • z.val.val = _
      rw [Collapse.blend_zero,one_smul]))
    rw [atCore _ _ _ hz,eq,hz]
  · intro x
    change H (1,x) ∈ D
    rcases casesX x with h|⟨z,hz⟩
    · rwa [atOld _ _ (hd h)]
    rw [atCore _ _ _ hz]
    exact rim_mem P D foot _ (stretch_end z)
  · exact fun t x hx => Subtype.ext (atOld t x (hd hx))

variable {n : ℕ} {A : Set (Sheet R k j)} {B : Set (Sheet R j k)} {g : Rel R}

/-- Record the successive choices of retained sublevel. -/
inductive History (J : Height R) (k j : ℕ) :
    ℝ → ℝ → Set R.W.X → Set R.W.X → Prop
  | empty (a : ℝ) (D) (hd : D ⊆ sublevel J.h a) : History J k j a a D D
  | one {a b : ℝ} (P : Piece J a b k j) (D) (hd : D ⊆ sublevel J.h a)
      (foot : range P.foot ⊆ D) : History J k j a b D (extend P D)
  | join {a b c : ℝ} {D U V}
      (l : History J k j a b D U) (r : History J k j b c U V) :
      History J k j a c D V

lemma History.facts {D U : Set R.W.X} (L : History J k j a b D U) :
    U ⊆ sublevel J.h b ∧ Retracts U D := by
  induction L with
  | empty a D hd => exact ⟨hd,Subset.rfl,Prod.snd,continuous_snd,fun _ => rfl,
      fun x => x.property,fun _ _ _ => rfl⟩
  | one P D hd hf => exact ⟨extend_sub P D hd,
      (onto_thin P D hd hf).trans (thin_retract P D hd hf)⟩
  | join _ _ l r => exact ⟨r.1,r.2.trans l.2⟩

lemma new_face (hd : D ⊆ sublevel J.h a) (w : Wall j k) :
    P.free w ∈ extend P D ↔ w.2.val ≠ 0 := by
  obtain ⟨z,hz,ez⟩ := P.high w
  have iff : z.val.1 ≠ 0 ↔ w.2.val ≠ 0 := by
    rw [hz]
    change radius (-1) P.size • w.2.val ≠ 0 ↔ _
    exact ⟨fun h he => h (by rw [he,smul_zero]),fun h => smul_ne_zero (Quadratic.radius_pos _ P.pos).ne' h⟩
  constructor
  · rintro ((h|⟨v,hv,e⟩)|⟨v,_,e⟩)
    · have eq : J.h (P.free w) = b := P.right.2.1 (mem_range_self _)
      exact (P.interval.2.1.not_ge (eq ▸ (show J.h (P.free w) ≤ a from hd h))).elim
    · have eq := P.emb.injective (e.trans ez.symm)
      exact iff.mp (eq ▸ (show v.val.1 ≠ 0 from hv))
    obtain ⟨u,h,_⟩ := (P.meet z v).mp (ez.trans e.symm)
    apply iff.mp
    rw [h]
    exact smul_ne_zero (Quadratic.radius_pos _ P.pos).ne'
      (norm_ne_zero_iff.mp (u.1.property.trans_ne one_ne_zero))
  intro h
  exact .inl (.inr ⟨z,iff.mpr h,ez⟩)

lemma along_piece (hd : D ⊆ sublevel J.h a) {x y} (h : P.graph x y) :
    y ∈ extend P D ↔ x ∈ D := by
  obtain ⟨v,hx,ht,rfl⟩ := h.2.2
  constructor
  · rintro ((l|i)|⟨w,hw,e⟩)
    · have le : J.h (P.outer v) ≤ a := hd l
      rw [P.height,ht] at le
      exact (P.interval.2.1.not_ge le).elim
    · exact (h.2.1 (topFace P ((P.height v).trans ht) (image_subset_range _ _ i))).elim
    have eq := P.exterior.1.injective e
    rw [← hx,← eq]
    exact hw
  intro l
  exact .inr ⟨v,show v.1.val ∈ D by rwa [hx],rfl⟩

lemma build (L : Layer J k j a b n g A B) (hd : D ⊆ sublevel J.h a)
    (feet : ∀ F ∈ A, range F ⊆ D) :
    ∃ U, History J k j a b D U ∧
      (∀ F ∈ B, ∀ w, F w ∈ U ↔ w.2.val ≠ 0) ∧
      ∀ x y, g x y → (y ∈ U ↔ x ∈ D) := by
  induction L generalizing D with
  | empty =>
    refine ⟨_,.empty _ _ hd,fun _ h => (notMem_empty _ h).elim,?_⟩
    rintro x y ⟨_,rfl⟩
    exact Iff.rfl
  | one P =>
    refine ⟨_,.one P D hd (feet _ (mem_singleton _)),?_,fun _ _ h => along_piece P D hd h⟩
    rintro F (rfl : F = P.free)
    exact new_face P D hd
  | @join a b c n m g h A B S T L M apart l r =>
    obtain ⟨U,hu,fu,gu⟩ := l D hd (fun F hf => feet F (.inl hf))
    have next (F) (hf : F ∈ S) : range F ⊆ U := by
      have pre (x) : ∃ y, g y (F x) :=
        (apart _ (footOutside M F hf x).1).resolve_right (footOutside M F hf x).2
      choose G hg using pre
      rintro _ ⟨x,rfl⟩
      exact (gu _ _ (hg x)).mpr (feet G (.inr ⟨F,hf,hg⟩) (mem_range_self x))
    obtain ⟨V,hv,fv,gv⟩ := r U hu.facts.1 next
    refine ⟨V,.join hu hv,?_,?_⟩
    · rintro F (hf|⟨G,hG,hF⟩) w
      · exact fv F hf w
      exact (gv _ _ (hF w)).trans (fu G hG w)
    rintro x z ⟨y,l,r⟩
    exact (gv _ _ r).trans (gu _ _ l)

lemma forWindow : ∃ U, History J q (r+2) 0 W.b (range R.lo) U ∧
    ∀ x ∈ Cut W, x ∈ U ↔ x ∈ Outside W := by
  have hd : range R.lo ⊆ sublevel J.h 0 := by
    rw [← J.bottom]
    exact fun x h => (show J.h x = 0 from h).le
  obtain ⟨U,L,free,along⟩ := build (range R.lo) W.low hd (fun F hF =>
    J.bottom ▸ ((layerMarkings W.low).1 F hF).2.1)
  refine ⟨U,L,fun x hx => ⟨fun hu => ⟨hx,?_⟩,fun ho => ?_⟩⟩
  · simp only [mem_iUnion]
    rintro ⟨F,hF,w,rfl⟩
    exact (free F hF _).mp hu Surgery.CrossingProof.disk_zero
  rcases freeCover W.low x hx with ⟨y,hy⟩|⟨F,hF,w,rfl⟩
  · exact (along _ _ hy).mpr (J.bottom ▸ (layerLevels W.low _ _ hy).1)
  apply (free F hF w).mpr
  intro e
  apply ho.2
  exact mem_iUnion₂.mpr ⟨F,hF,w.1,congrArg F (Prod.ext rfl
    (Subtype.ext (Surgery.CrossingProof.disk_zero.trans e.symm)))⟩

end Deleted

theorem row_of_inclusion [SimplyConnectedSpace E] (hp : regularCover p)
    (hq : 1 ≤ q) (van : LayerRemoval.Vanishes R q)
    (inject : ∀ U, Deleted.History J q (r+2) 0 W.b (range R.lo) U →
      (∀ x ∈ Cut W, x ∈ U ↔ x ∈ Outside W) →
      ∀ h : Outside W ⊆ U, Function.Injective (pushH q (cutIn p W h)))
    {F : Sheet R (r+2) q} (hF : F ∈ W.faces) : Row p W F := by
  obtain ⟨U,L,top⟩ := Deleted.forWindow W
  have sub : Outside W ⊆ U := fun x h => (top x h.1).mpr h
  obtain ⟨hu,bot,K,hK⟩ := L.facts
  exact row_of_lower p W hp hq van sub bot (inject U L top sub)
    (relax_onto p W hp bot hu hK) hF


namespace Points
open P202.LocalOrientation Topology QuadraticData HandleData
open P202.Homology.CellSums
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma iso_sub {A B : ModuleCat.{0} ℤ} (i : A ≅ B) :
    Subsingleton A ↔ Subsingleton B :=
  ⟨fun h => ⟨fun _ _ => i.toLinearEquiv.symm.injective (h.elim _ _)⟩,
   fun h => ⟨fun _ _ => i.toLinearEquiv.injective (h.elim _ _)⟩⟩

lemma near [T2Space X] [T2Space Y] {f : X → Y} (hf : IsEmbedding f)
    (x : X) (hn : range f ∈ 𝓝 (f x)) (m : ℕ) :
    Subsingleton (LocalGroup ℤ X x m) ↔ Subsingleton (LocalGroup ℤ Y (f x) m) := by
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp hn
  let e := hf.homeomorphOfSubsetRange sub
  let z : f ⁻¹' U := ⟨x,hx⟩
  have := openLocalInclusion_isIso ℤ _ (op.preimage hf.continuous) z m
  have := openLocalInclusion_isIso ℤ U op (e z) m
  let F := relativeHomologyFunctor ℤ ℤ (m : ℤ)
  exact (iso_sub (asIso (F.map (P202.LocalOrientation.openLocalInclusion _ z)))).symm.trans
    ((iso_sub (F.mapIso (localPairIsoOfHomeomorph e z))).trans
      (iso_sub (asIso (F.map (P202.LocalOrientation.openLocalInclusion U (e z))))))

lemma center {k j : ℕ} {a b : ℝ} (P : Piece J a b k j) {z : block k j P.size}
    (hz : z.val = 0) (m : ℕ) (ne : m ≠ d+1) :
    Subsingleton (LocalGroup ℤ R.W.X (P.inner z) m) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  apply (near P.emb z (SideMorse.Exchange.innerNeighborhood P hz) m).mp
  have hn : range (Subtype.val : block k j P.size → Plane k j) ∈ 𝓝 z.val := by
    rw [Subtype.range_coe,hz]
    have cf : Continuous (@f k j) := by unfold f; fun_prop
    have cr : Continuous (@QuadraticData.r k j) := by unfold QuadraticData.r; fun_prop
    change f ⁻¹' Icc (-1:ℝ) 1 ∩ QuadraticData.r ⁻¹' Iic P.size ∈ 𝓝 (0 : QuadraticData.Plane k j)
    exact Filter.inter_mem (cf.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by simp [f]) (by simp [f])))
      (cr.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simpa [QuadraticData.r] using P.pos)))
  apply (near IsEmbedding.subtypeVal z hn m).mpr
  let L : V (d+1) ≃L[ℝ] Plane k j :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [QuadraticData.Plane,V,Module.finrank_prod,P.dim])
  let e := (coordinateEuclideanHomeomorph (d+1)).trans L.toHomeomorph
  have h := (localEuclideanPositive ℤ d m).2 ne
  have eq : e (coordinateOrigin (d+1)) = z.val := by
    rw [hz]
    exact L.map_zero
  have t := (iso_sub ((relativeHomologyFunctor ℤ ℤ (m : ℤ)).mapIso
    (localPairIsoOfHomeomorph e (coordinateOrigin (d+1))))).mp
      (ModuleCat.isZero_iff_subsingleton.mp h)
  rw [eq] at t
  exact t

def prodSigma (Z I : Type) [TopologicalSpace Z] [TopologicalSpace I] [DiscreteTopology I] :
    Z × I ≃ₜ Σ _ : I, Z where
  toFun x := ⟨x.2,x.1⟩
  invFun x := (x.2,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : ∀ᶠ y : Z × I in 𝓝 x, y.2 = x.2 :=
      continuous_snd.continuousAt (isOpen_discrete {x.2} |>.mem_nhds rfl)
    exact (show Continuous (fun y : Z × I => (⟨x.2,y.1⟩ : Σ _ : I, Z)) from continuous_sigmaMk.comp continuous_fst).continuousAt.congr
      (h.mono fun y hy => by simp only [hy])
  continuous_invFun := continuous_sigma fun i => continuous_id.prodMk continuous_const

lemma overPoint [T2Space X] {p : E → X} (hp : IsCoveringMap p) (x : X)
    (m : ℕ) (zero : Subsingleton (LocalGroup ℤ X x m)) :
    Subsingleton (SupportedGroup ℤ E (p ⁻¹' {x}) m) := by
  obtain ⟨dis,U,hx,op,op',e,he⟩ := hp x
  let I := ↥(p ⁻¹' {x})
  let z : U := ⟨x,hx⟩
  have := openLocalInclusion_isIso ℤ U op z m
  have zero' : Subsingleton (LocalGroup ℤ U z m) :=
    (iso_sub (asIso (pushH m (P202.LocalOrientation.openLocalInclusion U z)))).mpr zero
  let V := p ⁻¹' U
  let K := p ⁻¹' ({x} : Set X)
  have := openSupportInclusion_isIso ℤ V op' K (isClosed_singleton.preimage hp.continuous)
    (preimage_mono (singleton_subset_iff.mpr hx)) m
  apply (iso_sub (asIso (pushH m (openSupportInclusion V K)))).mp
  let l := e.trans (prodSigma U I)
  let S : Set (Σ _ : I, ↥U) := {w | w.2 = z}
  have key (w : V) : w ∈ Subtype.val ⁻¹' K ↔ l w ∈ S := by
    change p w.val = x ↔ (e w).1 = z
    rw [← he w]
    rw [Subtype.ext_iff]
  apply (iso_sub ((relativeHomologyFunctor ℤ ℤ m).mapIso
    (supportedPairIsoOfHomeomorph l _ _ key))).mpr
  apply (iso_sub (sumRelativeHomologyIso ℤ ℤ I (localPair U z) m)).mp
  exact ⟨fun _ _ => Finsupp.ext fun _ => zero'.elim _ _⟩

lemma inclusion_inj {X : Type} {p : E → X} {A B C : Set X}
    (ab : A ⊆ B) (bc : B ⊆ C) (m : ℕ)
    (zero : Subsingleton (H (liftedPair p C B) (↑(m+1 : ℕ)))) :
    Function.Injective (pushH m (inc p A bc)) := by
  let e : DegreewiseShortExact (liftedSequence p C ab) :=
    (Surgery.SDeckHomology.deckTriple p (MonoidHom.id _) _ _ _ ab).2.choose
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact _ e).homology_exact₁ (↑(m+1 : ℕ)) m (by simp))
  apply (injective_iff_map_eq_zero (pushH m (inc p A bc)).hom).mpr
  let l := HandleHomology.flat p (A := A) bc
  let a := ((relativeHomologyFunctor ℤ ℤ m).mapIso l).toLinearEquiv
  intro x hx
  obtain ⟨y,rfl⟩ := a.surjective x
  have h : homologyMap (liftedSequence p C ab).f m y = 0 :=
    (Incidence.pushTwice (n := m) l.hom (inc p A bc) y).symm.trans hx
  obtain ⟨z,hz⟩ := (ex y).mp h
  rw [← hz,zero.elim z 0,map_zero,map_zero]

lemma deleteOne [T2Space X] {p : E → X} (hp : IsCoveringMap p) {C : Set X}
    (x : X) (hx : C ∈ 𝓝 x) (m : ℕ) (hz : Subsingleton (LocalGroup ℤ X x m)) :
    Subsingleton (H (liftedPair p C (C \ {x})) m) := by
  let z : C := ⟨x,mem_of_mem_nhds hx⟩
  have n : range (Subtype.val : C → X) ∈ 𝓝 z.val := by rw [Subtype.range_coe]; exact hx
  have zero := (near IsEmbedding.subtypeVal z n m).mpr hz
  have h := overPoint (hp.restrictPreimage C) z m zero
  have eq : (liftedPair p C (C \ {x})) =
      supportedPair (fullLift p C) (C.restrictPreimage p ⁻¹' {z}) := by
    unfold liftedPair supportedPair
    congr 1
    ext w
    change p w.val ∈ C ∧ p w.val ∉ ({x} : Set X) ↔ C.restrictPreimage p w ≠ z
    rw [and_iff_right (show p w.val ∈ C from w.property),Ne,Subtype.ext_iff]
    rfl
  rw [eq]
  exact h

lemma finite_inj [T2Space X] {p : E → X} (hp : IsCoveringMap p) (m : ℕ)
    {S : Set X} (fin : S.Finite) (zero : ∀ x ∈ S, Subsingleton (LocalGroup ℤ X x (m+1)))
    {A C : Set X} (sub : A ⊆ C \ S) (inside : S ⊆ interior C) :
    ∀ h : C \ S ⊆ C, Function.Injective (pushH m (inc p A h)) := by
  induction S,fin using Set.Finite.induction_on with
  | empty =>
    rw [sdiff_empty]
    intro h
    change Function.Injective (pushH m (𝟙 (liftedPair p C A)))
    unfold pushH
    rw [CategoryTheory.Functor.map_id]
    exact Function.injective_id
  | @insert x S hx fin ih =>
    have nx : C \ S ∈ 𝓝 x :=
      Filter.inter_mem (mem_interior_iff_mem_nhds.mp (inside (mem_insert _ _)))
        (fin.isClosed.isOpen_compl.mem_nhds hx)
    have sub' : A ⊆ C \ S := sub.trans (sdiff_subset_sdiff_right (subset_insert _ _))
    have old := ih (fun y h => zero y (mem_insert_of_mem _ h)) sub'
      ((subset_insert _ _).trans inside) sdiff_subset
    have eq : C \ insert x S = (C \ S) \ {x} := by ext; simp; tauto
    rw [eq] at sub ⊢
    intro h
    have step := inclusion_inj (p := p) sub sdiff_subset m
      (deleteOne hp x nx _ (zero x (mem_insert _ _)))
    change Function.Injective (pushH m (inc p A (show (C \ S) \ {x} ⊆ C \ S from sdiff_subset) ≫
      inc p A (show C \ S ⊆ C from sdiff_subset)))
    unfold pushH
    rw [CategoryTheory.Functor.map_comp]
    exact old.comp step

end Points

namespace Detect
open Topology

/-- A relatively open projection domain in the slab, together with a
lift of its endpoint projection. The omitted set meets the missing
cocores only in a finite set of interior points. -/
structure Projection (J : Height R) (p : E → R.W.X) (a b : ℝ) (U : Set R.W.X)
    (q : ℕ) where
  Z : Set R.W.X
  closed : IsClosed Z
  slabZ : Z ⊆ slab J.h a b
  away : Disjoint Z (level J.h b)
  S : Set R.W.X
  finite : S.Finite
  middle : ∀ x ∈ S, J.h x ∈ Ioo a b
  zero : ∀ x ∈ S, Subsingleton (LocalGroup ℤ R.W.X x (q+1))
  miss : Z ⊆ U ∪ S
  safe : Disjoint U S
  f : R.W.X → R.W.X
  cont : ContinuousOn f (slab J.h a b \ Z)
  top : MapsTo f (slab J.h a b \ Z) (level J.h b)
  ident : ∀ x ∈ level J.h b, f x = x
  test : ∀ x ∈ slab J.h a b \ Z, f x ∈ U ↔ x ∈ U
  lift : E → E
  clift : ContinuousOn lift (fullLift p (slab J.h a b \ Z))
  proj : ∀ x, p x ∈ slab J.h a b \ Z → p (lift x) = f (p x)
  fixed : ∀ x, p x ∈ level J.h b → lift x = x

theorem inject (hp : regularCover p) {U : Set R.W.X}
    (hU : U ⊆ Lower W) (cl : IsClosed (Lower W \ U))
    (e : ∀ x ∈ Cut W, x ∈ U ↔ x ∈ Outside W)
    (sub : Outside W ⊆ U) (L : Projection J p 0 W.b U q) :
    Function.Injective (pushH q (cutIn p W sub)) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let cov := P202.Topology.covering_to_library hp.1
  let Y := Lower W \ L.S
  have iy : Y ⊆ Lower W := sdiff_subset
  have sy : U ⊆ Y := fun _ hx => ⟨hU hx,disjoint_left.mp L.safe hx⟩
  have intS : L.S ⊆ interior (Lower W) :=
    fun x h => mem_interior_iff_mem_nhds.mpr
      ((SideMorse.Exchange.heightContinuous J).continuousAt.preimage_mem_nhds
        (Iic_mem_nhds (L.middle x h).2))
  have inj := Points.finite_inj cov q L.finite L.zero sy intS iy
  let Q := liftedPair p Y U
  let K : Set Q.space := {x | p x.val ∈ L.Z}
  have cp : Continuous (fun x : Q.space => p x.val) := cov.continuous.comp continuous_subtype_val
  have ck : IsClosed K := L.closed.preimage cp
  have ku : K ⊆ Q.subspace := fun x h => (L.miss h).resolve_right x.property.2
  have ou : IsOpen Q.subspace := by
    have eq : Q.subspace = (fun x : Q.space => p x.val) ⁻¹' (Lower W \ U)ᶜ := by
      ext x
      change p x.val ∈ U ↔ ¬ (p x.val ∈ Lower W ∧ p x.val ∉ U)
      rw [and_iff_right (show p x.val ∈ Lower W from x.property.1),not_not]
    rw [eq]
    exact cl.isOpen_compl.preimage cp
  let D : P202Specs.Excision.Data := ⟨Q,K,ku,by rw [ck.closure_eq,ou.interior_eq]; exact ku⟩
  have good (x : D.excised.space) : p x.val.val ∈ slab J.h 0 W.b \ L.Z :=
    ⟨⟨(J.bounds _).1,x.val.property.1⟩,x.property⟩
  have cy (x : (LevelPair p W).space) : p x.val ∈ Y :=
    ⟨(show J.h (p x.val) = W.b from x.property).le,
      fun h => (L.middle _ h).2.ne x.property⟩
  let a : LevelPair p W ⟶ D.excised :=
    ⟨TopCat.ofHom ⟨fun x => ⟨⟨x.val,cy x⟩,disjoint_right.mp L.away x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ h => sub h⟩
  have pr (x : D.excised.space) : p (L.lift x.val.val) ∈ Cut W :=
    (L.proj _ (good x)).symm ▸ L.top (good x)
  let b : D.excised ⟶ LevelPair p W :=
    ⟨TopCat.ofHom ⟨fun x => ⟨L.lift x.val.val,pr x⟩,
      (L.clift.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) good).subtype_mk _⟩,
      fun x h => (e _ (pr x)).mp (by rw [L.proj _ (good x)]; exact (L.test _ (good x)).mpr h)⟩
  have left : a ≫ b = 𝟙 _ := PairMap.ext _ _ (by
    ext x
    exact Subtype.ext (L.fixed _ x.property))
  have ai : Function.Injective (pushH q a) := by
    intro x y h
    have eq := congrArg (pushH q b) h
    rw [Incidence.pushTwice,Incidence.pushTwice,left] at eq
    unfold pushH at eq
    rw [CategoryTheory.Functor.map_id] at eq
    exact eq
  have := DiskCopies.excisionIso D q
  have di := (asIso (pushH q D.inclusion)).toLinearEquiv.injective
  change Function.Injective (pushH q ((a ≫ D.inclusion) ≫ inc p U iy))
  unfold pushH
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  exact inj.comp (di.comp ai)

open SideMorse.Exchange QuadraticData Deleted

variable {a b c : ℝ} {k j : ℕ} {D U V : Set R.W.X}
variable (P : Piece J a b k j)

lemma bottom_iff (foot : range P.foot ⊆ D) {x} (h : J.h x ≤ a) :
    x ∈ extend P D ↔ x ∈ D := by
  refine ⟨?_,fun hx => .inl (.inl hx)⟩
  rintro ((l|⟨z,_,rfl⟩)|⟨v,hv,rfl⟩)
  · exact l
  · exact on_foot P D foot _ ((Collapse.atBottom P _).mp h)
  rw [P.height] at h
  rw [P.start _ (le_antisymm h v.2.property.1)]
  exact hv

lemma inner_iff (hd : D ⊆ sublevel J.h a) (z) :
    P.inner z ∈ extend P D ↔ z.val.1 ≠ 0 := by
  refine ⟨?_,fun h => .inl (.inr ⟨z,h,rfl⟩)⟩
  rintro ((l|⟨v,hv,e⟩)|⟨v,_,e⟩)
  · have low := (Collapse.atBottom P _).mp (hd l)
    intro h
    rw [f,h,norm_zero] at low
    nlinarith
  · exact (P.emb.injective e) ▸ (show v.val.1 ≠ 0 from hv)
  obtain ⟨u,h,_⟩ := (P.meet z v).mp e.symm
  rw [h]
  exact smul_ne_zero (Quadratic.radius_pos _ P.pos).ne'
    (norm_ne_zero_iff.mp (u.1.property.trans_ne one_ne_zero))

lemma outer_iff (hd : D ⊆ sublevel J.h a) (foot : range P.foot ⊆ D) (v) :
    P.outer v ∈ extend P D ↔ v.1.val ∈ D := by
  refine ⟨?_,fun h => .inr ⟨v,h,rfl⟩⟩
  rintro ((l|⟨z,_,e⟩)|⟨w,hw,e⟩)
  · have le : J.h (P.outer v) ≤ a := hd l
    rw [P.height] at le
    rwa [← P.start v (le_antisymm le v.2.property.1)]
  · obtain ⟨u,_,h⟩ := (P.meet _ _).mp e
    exact foot ⟨_,h.symm⟩
  exact P.exterior.1.injective e ▸ (show w.1.val ∈ D from hw)

lemma closed_step (hd : D ⊆ sublevel J.h a) (foot : range P.foot ⊆ D)
    (cl : IsClosed (sublevel J.h a \ D)) : IsClosed (sublevel J.h b \ extend P D) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  have ci : IsClosedEmbedding P.inner := ⟨P.emb,(innerCompact P).isClosed⟩
  have co : IsClosedEmbedding P.outer := ⟨P.exterior.1,Upper.outerClosed P⟩
  let I := {z : block k j P.size | z.val.1 = 0}
  let O := {v : Collapse.Outer P | v.1.val ∈ sublevel J.h a \ D}
  have eq : sublevel J.h b \ extend P D =
      (sublevel J.h a \ D) ∪ P.inner '' I ∪ P.outer '' O := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      rcases le_total (J.h x) a with l|l
      · exact .inl (.inl ⟨l,fun h => hn (.inl (.inl h))⟩)
      have h : x ∈ range P.inner ∪ range P.outer := P.cover.symm ▸
        (show x ∈ slab J.h a b from ⟨l,hx⟩)
      rcases h with ⟨z,rfl⟩|⟨v,rfl⟩
      · exact .inl (.inr ⟨z,not_ne_iff.mp (fun e => hn (.inl (.inr ⟨z,e,rfl⟩))),rfl⟩)
      exact .inr ⟨v,⟨(show J.h v.1.val = a from v.1.property.1).le,
        fun h => hn (.inr ⟨v,h,rfl⟩)⟩,rfl⟩
    rintro ((h|⟨z,hz,rfl⟩)|⟨v,hv,rfl⟩)
    · exact ⟨sub_mono P.interval.2.1.le h.1,mt (bottom_iff P foot h.1).mp h.2⟩
    · exact ⟨(innerSlab P (mem_range_self z)).2,fun h => (inner_iff P hd z).mp h hz⟩
    exact ⟨(P.height v).trans_le v.2.property.2,mt (outer_iff P hd foot _).mp hv.2⟩
  rw [eq]
  exact (cl.union (ci.isClosedMap I (isClosed_eq continuous_subtype_val.fst continuous_const))).union
    (co.isClosedMap O (cl.preimage (continuous_subtype_val.comp continuous_fst)))

lemma history_closed (L : History J k j a b D U) (cl : IsClosed (sublevel J.h a \ D)) :
    IsClosed (sublevel J.h b \ U) := by
  induction L with
  | empty => exact cl
  | one P D hd foot => exact closed_step P hd foot cl
  | join _ _ l r => exact r (l cl)

lemma history_old (L : History J k j a b D U) {x} (hx : J.h x ≤ a) :
    x ∈ U ↔ x ∈ D := by
  induction L with
  | empty => exact Iff.rfl
  | one P _ _ foot => exact bottom_iff P foot hx
  | join l r left right =>
    have le : ∀ {a b D U}, History J k j a b D U → a ≤ b := by
      intro a b D U L
      induction L with
      | empty => exact le_rfl
      | one P _ _ _ => exact P.interval.2.1.le
      | join _ _ l r => exact l.trans r
    exact (right (hx.trans (le l))).trans (left hx)

lemma pasteOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B G : Set X}
    {f : X → Y} (ca : IsClosed A) (cb : IsClosed B) (h : G ⊆ A ∪ B)
    (l : ContinuousOn f (G ∩ A)) (r : ContinuousOn f (G ∩ B)) : ContinuousOn f G := by
  rw [continuousOn_iff_continuous_domRestrict]
  have a : ContinuousOn (fun x : G => f x.val) (Subtype.val ⁻¹' A) :=
    l.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.property,hx⟩
  have b : ContinuousOn (fun x : G => f x.val) (Subtype.val ⁻¹' B) :=
    r.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.property,hx⟩
  apply continuousOn_univ.mp
  exact (a.union_of_isClosed b (ca.preimage continuous_subtype_val)
    (cb.preimage continuous_subtype_val)).mono (fun x _ => h x.property)

lemma joinProj (hp : regularCover p) (ab : a ≤ b) (bc : b ≤ c)
    (old : ∀ x, J.h x ≤ b → (x ∈ V ↔ x ∈ U))
    (L : Projection J p a b U q) (M : Projection J p b c V q) :
    Nonempty (Projection J p a c V q) := by
  classical
  let A := slab J.h a b
  let B := slab J.h b c
  let Z := L.Z ∪ (A ∩ L.f ⁻¹' M.Z) ∪ M.Z
  have ca : IsClosed A := isClosed_Icc.preimage (heightContinuous J)
  have cb : IsClosed B := isClosed_Icc.preimage (heightContinuous J)
  have cz : IsClosed Z := by
    obtain ⟨T,ct,eq⟩ := (continuousOn_iff_isClosed.mp L.cont) _ M.closed
    have e : L.Z ∪ (A ∩ L.f ⁻¹' M.Z) = L.Z ∪ (A ∩ T) := by
      ext x
      by_cases h : x ∈ L.Z
      · exact iff_of_true (.inl h) (.inl h)
      have ex := Set.ext_iff.mp eq x
      change x ∈ L.f ⁻¹' M.Z ∩ (A \ L.Z) ↔ x ∈ T ∩ (A \ L.Z) at ex
      simp only [mem_union,mem_inter_iff,mem_sdiff,h,not_false_eq_true,and_true,false_or] at ex ⊢
      exact (and_comm.trans ex).trans and_comm
    exact (e.symm ▸ L.closed.union (ca.inter ct) : IsClosed (L.Z ∪ (A ∩ L.f ⁻¹' M.Z))).union M.closed
  let G := slab J.h a c \ Z
  have left (x) (h : x ∈ G) (l : x ∈ A) : x ∈ A \ L.Z :=
    ⟨l,fun t => h.2 (.inl (.inl t))⟩
  have mid (x) (h : x ∈ G) (l : x ∈ A) : L.f x ∈ B \ M.Z := by
    have eq : J.h (L.f x) = b := L.top (left x h l)
    exact ⟨⟨eq.ge,eq.le.trans bc⟩,fun t => h.2 (.inl (.inr ⟨l,t⟩))⟩
  have right (x) (h : x ∈ G) (r : x ∈ B) : x ∈ B \ M.Z :=
    ⟨r,fun t => h.2 (.inr t)⟩
  have both : G ⊆ A ∪ B := fun x h =>
    (le_total (J.h x) b).imp (fun l => ⟨h.1.1,l⟩) (fun r => ⟨r,h.1.2⟩)
  let f (x) := if J.h x ≤ b then M.f (L.f x) else M.f x
  let lift (x) := if J.h (p x) ≤ b then M.lift (L.lift x) else M.lift x
  have fr (x) (h : x ∈ B) : f x = M.f x := by
    unfold f
    split
    · rename_i l
      rw [L.ident _ (le_antisymm l h.1)]
    rfl
  have lr (x) (h : p x ∈ B) : lift x = M.lift x := by
    unfold lift
    split
    · rename_i l
      rw [L.fixed _ (le_antisymm l h.1)]
    rfl
  refine ⟨⟨Z,cz,?_,?_,L.S ∪ M.S,L.finite.union M.finite,?_,?_,?_,?_,
    f,?_,?_,?_,?_,lift,?_,?_,?_⟩⟩
  · rintro x ((h|h)|h)
    · exact ⟨(L.slabZ h).1,(L.slabZ h).2.trans bc⟩
    · exact ⟨h.1.1,h.1.2.trans bc⟩
    exact ⟨ab.trans (M.slabZ h).1,(M.slabZ h).2⟩
  · apply disjoint_left.mpr
    rintro x ((h|h)|h) (hx : J.h x = c)
    · exact disjoint_left.mp L.away h (le_antisymm (L.slabZ h).2 (bc.trans_eq hx.symm))
    · have eq : J.h x = b := le_antisymm h.1.2 (bc.trans_eq hx.symm)
      exact disjoint_left.mp M.away (show x ∈ M.Z by rw [← L.ident x eq]; exact h.2) hx
    exact disjoint_left.mp M.away h hx
  · rintro x (h|h)
    · exact ⟨(L.middle x h).1,(L.middle x h).2.trans_le bc⟩
    exact ⟨ab.trans_lt (M.middle x h).1,(M.middle x h).2⟩
  · rintro x (h|h)
    · exact L.zero _ h
    exact M.zero _ h
  · rintro x ((h|h)|h)
    · exact (L.miss h).imp (old _ (L.slabZ h).2).mpr Or.inl
    · by_cases z : x ∈ L.Z
      · exact (L.miss z).imp (old _ (L.slabZ z).2).mpr Or.inl
      have eq : J.h (L.f x) = b := L.top ⟨h.1,z⟩
      have v := (M.miss h.2).resolve_right (fun t => (M.middle _ t).1.ne eq.symm)
      exact .inl ((old _ h.1.2).mpr ((L.test _ ⟨h.1,z⟩).mp ((old _ eq.le).mp v)))
    exact (M.miss h).imp_right Or.inr
  · apply disjoint_left.mpr
    rintro x hx (h|h)
    · exact disjoint_left.mp L.safe ((old _ (L.middle _ h).2.le).mp hx) h
    exact disjoint_left.mp M.safe hx h
  · apply pasteOn ca cb both
    · exact (M.cont.comp (L.cont.mono (fun x hx => left x hx.1 hx.2))
        (fun x hx => mid x hx.1 hx.2)).congr (fun _ hx => if_pos hx.2.2)
    exact (M.cont.mono (fun x hx => right x hx.1 hx.2)).congr (fun x hx => fr x hx.2)
  · intro x hx
    rcases both hx with h|h
    · rw [show f x = M.f (L.f x) from if_pos h.2]
      exact M.top (mid x hx h)
    rw [fr x h]
    exact M.top (right x hx h)
  · intro x hx
    exact (fr _ ⟨bc.trans_eq (Eq.symm hx),le_of_eq hx⟩).trans (M.ident x hx)
  · intro x hx
    rcases both hx with h|h
    · have eq : J.h (L.f x) = b := L.top (left x hx h)
      rw [show f x = M.f (L.f x) from if_pos h.2,M.test _ (mid x hx h),old _ eq.le,
        L.test _ (left x hx h),old _ h.2]
    rw [fr _ h,M.test _ (right x hx h)]
  · have cp := (P202.Topology.covering_to_library hp.1).continuous
    apply pasteOn (ca.preimage cp) (cb.preimage cp) (fun x hx => both hx)
    · apply (M.clift.comp (L.clift.mono (fun x hx => left (p x) hx.1 hx.2)) ?_).congr
      · exact fun x hx => if_pos (show J.h (p x) ≤ b from hx.2.2)
      intro x hx
      change p (L.lift x) ∈ B \ M.Z
      rw [L.proj _ (left _ hx.1 hx.2)]
      exact mid _ hx.1 hx.2
    exact (M.clift.mono (fun x hx => right (p x) hx.1 hx.2)).congr (fun x hx => lr _ hx.2)
  · intro x hx
    rcases both hx with h|h
    · have eq := L.proj _ (left _ hx h)
      have y : p (L.lift x) ∈ B \ M.Z := by rw [eq]; exact mid _ hx h
      simp only [lift,f,if_pos (show J.h (p x) ≤ b from h.2),M.proj _ y,eq]
    rw [lr _ h,fr _ h,M.proj _ (right _ hx h)]
  · intro x hx
    exact (lr _ ⟨bc.trans_eq (Eq.symm hx),le_of_eq hx⟩).trans (M.fixed x hx)

namespace Up
open HandleData
open Collapse (blend polar norm_polar continuous_polar rad_sq rad_zero)

variable {s : ℝ}
abbrev Domain (k j : ℕ) (s : ℝ) := {z : block k j s // z.val.2 ≠ 0}

def time (u : unitInterval) (z : Domain k j s) := blend u (f z.val.val) 1

def rise (u : unitInterval) (z : Domain k j s) :=
  (polar z.val.val.1 (radius (-time u z) (QuadraticData.r z.val.val)),
    polar z.val.val.2 (radius (time u z) (QuadraticData.r z.val.val)))

lemma vanish (u : unitInterval) (z : Domain k j s) (hx : z.val.val.1 = 0) :
    radius (-time u z) (QuadraticData.r z.val.val) = 0 := by
  have hr : QuadraticData.r z.val.val = 0 := by simp [QuadraticData.r,hx]
  have hf : 0 ≤ f z.val.val := by simp [f,hx,sq_nonneg]
  rw [hr]
  apply rad_zero
  unfold time blend
  exact neg_nonpos.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) hf)
    (mul_nonneg u.property.1 zero_le_one))

lemma coords (u : unitInterval) (z : Domain k j s) :
    f (rise u z) = time u z ∧ QuadraticData.r (rise u z) = QuadraticData.r z.val.val := by
  have hs := (Collapse.rmem z.val.property).1
  have n₁ : ‖(rise u z).1‖ = radius (-time u z) (QuadraticData.r z.val.val) :=
    norm_polar _ (Real.sqrt_nonneg _) (vanish u z)
  have n₂ : ‖(rise u z).2‖ = radius (time u z) (QuadraticData.r z.val.val) :=
    norm_polar _ (Real.sqrt_nonneg _) (fun h => (z.property h).elim)
  have e := Real.sq_sqrt (show 0 ≤ (time u z)^2 + 4 * QuadraticData.r z.val.val by positivity)
  rw [f,QuadraticData.r]
  rw [n₁,n₂,rad_sq _ hs,rad_sq _ hs,neg_sq]
  constructor
  · ring
  · nlinarith

def move (p : unitInterval × Domain k j s) : block k j s :=
  ⟨rise p.1 p.2,by
    obtain ⟨h,g⟩ := coords p.1 p.2
    exact ⟨h.symm ▸ Collapse.blend_mem _ p.2.val.property.1 ⟨by norm_num,le_rfl⟩,
      g.trans_le p.2.val.property.2⟩⟩

lemma cont : Continuous (move (k := k) (j := j) (s := s)) := by
  have cu : Continuous (fun p : unitInterval × Domain k j s => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have cx : Continuous (fun p : unitInterval × Domain k j s => p.2.val.val.1) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).fst
  have cy : Continuous (fun p : unitInterval × Domain k j s => p.2.val.val.2) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).snd
  have cf := (cy.norm.pow 2).sub (cx.norm.pow 2)
  have cr := (cx.norm.pow 2).mul (cy.norm.pow 2)
  have ct : Continuous (fun p : unitInterval × Domain k j s => time p.1 p.2) :=
    ((continuous_const.sub cu).mul cf).add (cu.mul continuous_const)
  have rad {X : Type} [TopologicalSpace X] {a c : X → ℝ}
      (ha : Continuous a) (hc : Continuous c) : Continuous (fun p => radius (a p) (c p)) :=
    ((((ha.pow 2).add (continuous_const.mul hc)).sqrt.add ha).div_const 2).sqrt
  exact ((continuous_polar cx (rad ct.neg cr) (fun _ => Real.sqrt_nonneg _)
    (fun p => vanish _ p.2)).prodMk
    (continuous_polar cy (rad ct cr) (fun _ => Real.sqrt_nonneg _)
      (fun p h => (p.2.property h).elim))).subtype_mk _

lemma stationary (u : unitInterval) (z : Domain k j s) (h : time u z = f z.val.val) :
    move (u,z) = z.val := by
  have ht : Collapse.T s 0 z.val.val = f z.val.val := by simp [Collapse.T]
  have hr : Collapse.S s 0 z.val.val = QuadraticData.r z.val.val := by simp [Collapse.S]
  apply Subtype.ext
  change rise u z = _
  rw [← show Collapse.move s 0 z.val.val = z.val.val from Collapse.stationary _ ht hr]
  simp only [rise,Collapse.move,ht,hr,h]

lemma atTop (z : Domain k j s) : f (move (1,z)).val = 1 :=
  (coords 1 z).1.trans (Collapse.blend_one _ _)

lemma test (z : Domain k j s) :
    (move (1,z)).val.1 ≠ 0 ↔ z.val.val.1 ≠ 0 := by
  constructor
  · intro h e
    apply h
    change polar z.val.val.1 _ = _
    simp [polar,e]
  intro h eq
  have hr := (coords 1 z).2
  change QuadraticData.r (move (1,z)).val = _ at hr
  have pos : 0 < QuadraticData.r z.val.val := mul_pos
    (pow_pos (norm_pos_iff.mpr h) _) (pow_pos (norm_pos_iff.mpr z.property) _)
  rw [← hr,QuadraticData.r,eq,norm_zero] at pos
  simp at pos

def Z := P.inner '' {z | z.val.2 = 0}
def G := slab J.h a b \ Z P
def i (z : Domain k j P.size) := P.inner z.val

def slide (u : unitInterval) (v : Collapse.Outer P) : Collapse.Outer P :=
  (v.1,⟨blend u v.2.val b,Collapse.blend_mem u v.2.property ⟨P.interval.2.1.le,le_rfl⟩⟩)

lemma agree (u : unitInterval) (z : Domain k j P.size) (v : Collapse.Outer P)
    (e : i P z = P.outer v) :
    P.inner (move (u,z)) = P.outer (slide P u v) := by
  obtain ⟨w,hw,hv⟩ := (P.meet z.val v).mp e
  apply (P.meet _ _).mpr
  refine ⟨w,?_,hv⟩
  let t := 2*(v.2.val-a)/(b-a)-1
  have eq : QuadraticData.coords z.val.val = (dirs w,t,P.size) := by
    rw [hw,Quadratic.coords_recover w _ _ P.pos]
  have et : f z.val.val = t := congrArg (fun x => x.2.1) eq
  have er : QuadraticData.r z.val.val = P.size := congrArg (fun x => x.2.2) eq
  change recover ((QuadraticData.coords z.val.val).1,time u z,QuadraticData.r z.val.val) = _
  have ht : time u z = 2*((slide P u v).2.val-a)/(b-a)-1 := by
    simp only [time,et,t,slide,blend]
    field_simp [sub_ne_zero.mpr P.interval.2.1.ne']
    <;> ring
  rw [eq,ht,er]

lemma cover : G P ⊆ range (i P) ∪ range P.outer := by
  intro x hx
  have h : x ∈ range P.inner ∪ range P.outer := by rw [P.cover]; exact hx.1
  rcases h with ⟨z,rfl⟩|g
  · exact .inl ⟨⟨z,fun e => hx.2 ⟨z,e,rfl⟩⟩,rfl⟩
  exact .inr g

lemma glued :
    ∃ H : unitInterval × R.W.X → R.W.X,
      ContinuousOn H (Prod.snd ⁻¹' G P) ∧
      (∀ u z, H (u,i P z) = P.inner (move (u,z))) ∧
      (∀ u v, H (u,P.outer v) = P.outer (slide P u v)) := by
  classical
  let := R.W.smooth.topologicalManifold.hausdorff
  have emb : IsEmbedding (i P) := P.emb.comp IsEmbedding.subtypeVal
  let H (p : unitInterval × R.W.X) :=
    if h : p.2 ∈ range (i P) then P.inner (move (p.1,h.choose))
    else if g : p.2 ∈ range P.outer then P.outer (slide P p.1 g.choose)
    else p.2
  have inn (u z) : H (u,i P z) = P.inner (move (u,z)) := by
    have h : i P z ∈ range (i P) := mem_range_self _
    simp only [H,dite_eq_left h,emb.injective h.choose_spec]
  have out (u v) : H (u,P.outer v) = P.outer (slide P u v) := by
    by_cases h : P.outer v ∈ range (i P)
    · obtain ⟨z,hz⟩ := h
      rw [← hz,inn,agree P u z v hz]
    have g : P.outer v ∈ range P.outer := mem_range_self _
    simp only [H,dite_eq_right h,dite_eq_left g,P.exterior.1.injective g.choose_spec]
  refine ⟨H,?_,inn,out⟩
  have c : Continuous (fun p : unitInterval × Collapse.Outer P => slide P p.1 p.2) := by
    unfold slide blend
    fun_prop
  have ci := Collapse.cont_range emb (P.emb.continuous.comp cont) inn
  have co := Collapse.cont_range P.exterior.1 (P.exterior.1.continuous.comp c) out
  apply pasteOn ((innerCompact P).isClosed.preimage continuous_snd)
    ((Upper.outerClosed P).preimage continuous_snd)
  · intro p hp
    change p.2 ∈ range P.inner ∪ range P.outer
    rw [P.cover]
    exact (show p.2 ∈ G P from hp).1
  · apply ci.mono
    rintro ⟨u,x⟩ ⟨hx,⟨z,hz⟩⟩
    change P.inner z = x at hz
    subst x
    exact ⟨⟨z,fun e => (show P.inner z ∈ G P from hx).2 ⟨z,e,rfl⟩⟩,rfl⟩
  exact co.mono inter_subset_right

lemma top_iff (z) : J.h (P.inner z) = b ↔ f z.val = 1 := by
  rw [P.time]
  constructor
  · intro h
    have e : (b-a) * ((f z.val + 1)/2) = (b-a) * 1 := by linarith
    linarith [mul_left_cancel₀ (sub_ne_zero.mpr P.interval.2.1.ne') e]
  intro h
  rw [h]
  ring

lemma away : Disjoint (Z P) (level J.h b) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ h
  have e := (top_iff P z).mp h
  change z.val.2 = 0 at hz
  rw [f,hz,norm_zero] at e
  nlinarith [sq_nonneg ‖z.val.1‖]

lemma at_level {x} (h : J.h x = b) : x ∈ G P :=
  ⟨⟨P.interval.2.1.le.trans_eq h.symm,h.le⟩,fun g => disjoint_left.mp (away P) g h⟩

lemma hom (hd : D ⊆ sublevel J.h a) (foot : range P.foot ⊆ D) :
    ∃ H : unitInterval × R.W.X → R.W.X,
      ContinuousOn H (Prod.snd ⁻¹' G P) ∧
      (∀ x ∈ G P, H (0,x) = x) ∧ (∀ x ∈ G P, J.h (H (1,x)) = b) ∧
      (∀ u x, J.h x = b → H (u,x) = x) ∧
      ∀ x ∈ G P, H (1,x) ∈ extend P D ↔ x ∈ extend P D := by
  obtain ⟨H,c,inn,out⟩ := glued P
  refine ⟨H,c,?_,?_,?_,?_⟩
  · intro x hx
    rcases cover P hx with ⟨z,rfl⟩|⟨v,rfl⟩
    · rw [inn,stationary 0 z (Collapse.blend_zero _ _)]
      rfl
    rw [out]
    exact congrArg P.outer (Prod.ext rfl (Subtype.ext (Collapse.blend_zero _ _)))
  · intro x hx
    rcases cover P hx with ⟨z,rfl⟩|⟨v,rfl⟩
    · rw [inn,top_iff]
      exact atTop z
    rw [out,P.height]
    exact Collapse.blend_one _ _
  · intro u x hx
    rcases cover P (at_level P hx) with ⟨z,rfl⟩|⟨v,rfl⟩
    · have eq := (top_iff P z.val).mp hx
      rw [inn,stationary u z (by rw [time,eq,Collapse.blend_same])]
      rfl
    rw [P.height] at hx
    rw [out]
    exact congrArg P.outer (Prod.ext rfl (Subtype.ext (by simp [slide,hx])))
  intro x hx
  rcases cover P hx with ⟨z,rfl⟩|⟨v,rfl⟩
  · rw [inn,i,inner_iff P hd,inner_iff P hd]
    exact test z
  rw [out,outer_iff P hd foot,outer_iff P hd foot]
  rfl

lemma one (hp : regularCover p) (ne : q+1 ≠ d+1)
    (hd : D ⊆ sublevel J.h a) (foot : range P.foot ⊆ D) :
    Nonempty (Projection J p a b (extend P D) q) := by
  classical
  let := R.W.smooth.topologicalManifold.hausdorff
  obtain ⟨z,hz,_⟩ := P.critical
  obtain ⟨H,c,start,top,fix,tst⟩ := hom P hd foot
  let cov := P202.Topology.covering_to_library hp.1
  let Y := fullLift p (G P)
  let F : C(unitInterval × Y,R.W.X) := ⟨fun v => H (v.1,p v.2.val),
    c.comp_continuous (continuous_fst.prodMk
      (cov.continuous.comp (continuous_subtype_val.comp continuous_snd))) (fun v => v.2.property)⟩
  let g : C(Y,E) := ⟨Subtype.val,continuous_subtype_val⟩
  have st (x) : F (0,x) = p (g x) := start _ x.property
  let L := cov.liftHomotopy F g st
  have proj (t x) : p (L (t,x)) = H (t,p x.val) :=
    congrFun (cov.liftHomotopy_lifts F g st) (t,x)
  let lift (x : E) := if h : x ∈ Y then L (1,⟨x,h⟩) else x
  refine ⟨⟨Z P,?_,(image_subset_range _ _).trans (fun _ h => innerSlab P h),away P,
    {P.inner z},finite_singleton _,?_,?_,?_,?_,fun x => H (1,x),?_,fun _ => top _,
    fun _ => fix 1 _,tst,lift,?_,?_,?_⟩⟩
  · have ci : IsClosedEmbedding P.inner := ⟨P.emb,(innerCompact P).isClosed⟩
    exact ci.isClosedMap _ (isClosed_eq continuous_subtype_val.snd continuous_const)
  · rintro x (rfl : x = P.inner z)
    rw [P.time,hz]
    simp only [f,Prod.fst_zero,Prod.snd_zero,norm_zero,mem_Ioo]
    constructor <;> linarith [P.interval.2.1]
  · rintro x (rfl : x = P.inner z)
    exact Points.center P hz _ ne
  · rintro _ ⟨w,hw,rfl⟩
    by_cases h : w.val.1 = 0
    · right
      exact congrArg P.inner (Subtype.ext (by rw [hz]; exact Prod.ext h hw))
    exact .inl ((inner_iff P hd w).mpr h)
  · apply disjoint_left.mpr
    rintro x hx (rfl : x = P.inner z)
    exact (inner_iff P hd z).mp hx (by rw [hz]; rfl)
  · exact c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp (continuous_const.prodMk (continuous_id : Continuous (id : ↥Y → ↥Y)))).congr
      (fun x => by
        change L (1,x) = lift x.val
        unfold lift
        split
        · rfl
        · rename_i hn; exact (hn x.property).elim)
  · intro x hx
    rw [show lift x = L (1,⟨x,hx⟩) from dite_eq_left hx]
    exact proj _ _
  intro x hx
  have hy : x ∈ Y := at_level P hx
  let y : Y := ⟨x,hy⟩
  have path : Continuous (fun t => L (t,y)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  rw [show lift x = L (1,y) from dite_eq_left hy]
  exact congrFun (cov.eq_of_comp_eq path (continuous_const (y := x))
    (funext fun t => (proj t y).trans (fix t _ hx)) 0 (cov.liftHomotopy_zero F g st y)) 1

end Up

lemma make (hp : regularCover p) (ne : q+1 ≠ d+1) (L : History J k j a b D U) :
    a ≤ b ∧ Nonempty (Projection J p a b U q) := by
  induction L with
  | empty a D hd =>
    refine ⟨le_rfl,⟨⟨∅,isClosed_empty,empty_subset _,(by simp),
      ∅,finite_empty,?_,?_,empty_subset _,(by simp),
      id,continuous_id.continuousOn,?_,fun _ _ => rfl,fun _ _ => Iff.rfl,
      id,continuous_id.continuousOn,fun _ _ => rfl,fun _ _ => rfl⟩⟩⟩
    · exact fun _ h => h.elim
    · exact fun _ h => h.elim
    exact fun _ h => le_antisymm h.1.2 h.1.1
  | one P D hd hf => exact ⟨P.interval.2.1.le,Up.one p P hp ne hd hf⟩
  | join l r left right =>
    obtain ⟨ab,⟨L⟩⟩ := left
    obtain ⟨bc,⟨M⟩⟩ := right
    exact ⟨ab.trans bc,joinProj p hp ab bc (fun _ h => history_old r h) L M⟩

end Detect

theorem row : rowType := by
  intro d q r R J W hd hq bound dim conn iso van E _ _ p hp F hF
  refine row_of_inclusion p W hp (by omega) van ?_ hF
  intro U L e sub
  obtain ⟨_,⟨proj⟩⟩ := Detect.make p hp (q := q) (by omega) L
  have eq : sublevel J.h 0 = range R.lo := by
    rw [← J.bottom]
    ext x
    exact ⟨fun h => le_antisymm h (J.bounds x).1,fun h => (show J.h x = 0 from h).le⟩
  have cl := Detect.history_closed L (by rw [eq,sdiff_self]; exact isClosed_empty)
  exact Detect.inject p W hp L.facts.1 cl e sub proj

end IndexGeometry.TOP08.LayerRows
