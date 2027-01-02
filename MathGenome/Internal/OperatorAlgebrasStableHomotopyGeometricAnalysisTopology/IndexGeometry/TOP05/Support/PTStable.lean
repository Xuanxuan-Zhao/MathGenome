import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTStable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTransitions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLabels

noncomputable section
open Set P202.Cellular JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.PTStable
open BordismSpec Result44Spec StructuredZeroSpec IndexGeometry.TOP05.Sequential SpaceBridge ThomLevels
set_option maxHeartbeats 1000000

theorem models (G : StructureGroup) (hg : G ≠ .framed) :
    ∃ E, Model G E := by
  obtain ⟨_,_,mc,mon,sym,cof,mh,sh,br,B,D,_,ho,hs,hu⟩ := ThomSpectra.thomSpectra
  cases G with
  | framed => exact (hg rfl).elim
  | O =>
    obtain ⟨A,R,d,red,blocks,cmp,step,_⟩ := ho
    exact ⟨⟨⟨A.level,d⟩,A.cg⟩,A,R,d,red,blocks,cmp,rfl,step⟩
  | SO =>
    obtain ⟨A,R,d,red,blocks,cmp,step,_⟩ := hs
    exact ⟨⟨⟨A.level,d⟩,A.cg⟩,A,R,d,red,blocks,cmp,rfl,step⟩
  | U =>
    obtain ⟨A,R,d,E,red,blocks,cmp,_,step,h,_⟩ := hu
    exact ⟨E,A,R,d,red,blocks,cmp,h,step⟩

variable (E : SequentialSpectrum.{0}) (X Y : TopCat.{0}) [CWStructure X] [CWStructure Y]

def steps : StepMaps E X := (ThomLabels.tensorSeq E (ThomLabels.full X)).obj.structureMap

theorem labeled : ThomLabelSpec.labeled E (Spaces.plus X) (steps E X) :=
  ThomLabels.labeled E (ThomLabels.full X)

abbrev spectrum := tensor E X (steps E X)

variable {X Y}
def labels (u : C(X,Y)) : SpectrumMap (spectrum E X) (spectrum E Y) :=
  (ThomLabels.right (B := ThomLabels.full X) (C := ThomLabels.full Y) E
    (TheoriesSpec.plusMap (A := X) (X := Y) u)).hom

theorem labels_apply (u : C(X,Y)) (r) (a : E.obj.stage r) (x : X) :
    (labels E u).level r (smashPoint _ _ a (Sum.inl x)) =
    smashPoint _ _ a (Sum.inl (u x)) := rfl

open scoped Topology.Homotopy
open CategoryTheory CategoryTheory.Limits StableModel.Cubes
variable {d : ℕ} {W : BasedSpace.{0}}

abbrev Box (d : ℕ) := Fin d → I

def Split (j : Fin d) (a b c : CubicalLoop d W) : Prop :=
  ∀ v : Box d, ((v j : ℝ) ≤ 1/2 → b v = W.point ∧ c v = a v) ∧
    (1/2 ≤ (v j : ℝ) → a v = W.point ∧ c v = b v)

private def stretch (x : I) : ℝ := max (2*x.val-1) (min (2*x.val) (1/2))

private def move (s x : I) : I :=
  projIcc 0 1 zero_le_one ((1-s.val)*x.val + s.val * stretch x)

private lemma move_zero (x : I) : move 0 x = x := by
  simp [move]

private lemma move_edge (s x : I) (h : x = 0 ∨ x = 1) : move s x = x := by
  rcases h with rfl|rfl
  · norm_num [move,stretch]
  · norm_num [move,stretch]

lemma split_hom {j : Fin d} {a b c : CubicalLoop d W} (h : Split j a b c) :
    GenLoop.Homotopic c (GenLoop.transAt j a b) := by
  let U := fun p : I × Box d => Function.update p.2 j (move p.1 (p.2 j))
  have cu : Continuous U := by
    apply continuous_snd.update
    unfold move stretch
    fun_prop
  refine ⟨{ toFun := fun p => c (U p)
            continuous_toFun := c.1.continuous.comp cu
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    simp [U,move_zero]
  · intro x
    change c (Function.update x j (move 1 (x j))) = GenLoop.transAt j a b x
    simp only [GenLoop.transAt,GenLoop.coe_copy,move,show (↑(1:I):ℝ) = 1 from rfl,sub_self,
      zero_mul,zero_add,one_mul,stretch]
    have hx := (x j).property
    have H (t : I) := h (Function.update x j t)
    simp only [Function.update_self] at H
    have m : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    have mid := ((H ⟨_,m⟩).1 le_rfl).2.trans ((H ⟨_,m⟩).2 le_rfl).1
    by_cases e : (x j : ℝ) ≤ 1/2
    · rw [ite_eq_left e,max_eq_right (le_min (by linarith) (by linarith))]
      have w : 2*(x j : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith⟩
      by_cases l : 2*(x j : ℝ) ≤ 1/2
      · rw [min_eq_left l,projIcc_of_mem _ w]
        exact ((H ⟨_,w⟩).1 l).2
      · rw [min_eq_right (le_of_not_ge l),projIcc_of_mem _ m,projIcc_of_mem _ w]
        exact mid.trans ((H ⟨_,w⟩).2 (le_of_not_ge l)).1.symm
    · rw [ite_eq_right e,min_eq_right (by linarith)]
      have w : 2*(x j : ℝ)-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hx.2]⟩
      by_cases l : 1/2 ≤ 2*(x j : ℝ)-1
      · rw [max_eq_left l,projIcc_of_mem _ w]
        exact ((H ⟨_,w⟩).2 l).2
      · rw [max_eq_right (le_of_not_ge l),projIcc_of_mem _ w,projIcc_of_mem _ m]
        exact mid.trans ((H ⟨_,w⟩).1 (le_of_not_ge l)).1.symm
  · rintro s x ⟨i,hi⟩
    refine (GenLoop.boundary c _ ⟨i,?_⟩).trans (GenLoop.boundary c x ⟨i,hi⟩).symm
    change U (s,x) i = 0 ∨ U (s,x) i = 1
    by_cases e : i = j
    · subst i
      simpa [U,move_edge s _ hi] using hi
    · simpa [U,e] using hi


section Colimit
variable {A B : Spectrum.{0}} {r n : ℕ}

def atTail (A : Spectrum.{0}) (n m : ℕ) (a : LoopAt A n m) : stablePi A n :=
  colimit.ι (stablePiDiagram A n) m (cl (E := A) (j := n) (m := m) a)

lemma dimensions (hd : d = n+r) (h : 2 ≤ d) :
    ∃ m, r = tailStart n + m ∧ d = excessDegree n + m + 2 := by
  refine ⟨r - tailStart n,?_⟩
  unfold tailStart excessDegree
  omega

def atDims (A : Spectrum.{0}) (n m : ℕ) (hr : r = tailStart n + m)
    (hd : d = excessDegree n + m + 2) (a : CubicalLoop d (A.stage r)) : stablePi A n := by
  subst r d
  exact atTail A n m a

def high (hd : d = n+r) (h : 2 ≤ d) (a : CubicalLoop d (A.stage r)) : stablePi A n :=
  atDims A n (dimensions hd h).choose (dimensions hd h).choose_spec.1
    (dimensions hd h).choose_spec.2 a

set_option backward.isDefEq.respectTransparency false
def value {d r : ℕ} (hd : d = n+r) (a : CubicalLoop d (A.stage r)) : stablePi A n :=
  if h : 2 ≤ d then high hd h a else value (r := r+1) (congrArg Nat.succ hd) (advance A r a)
termination_by 2-d
decreasing_by omega

lemma value_tail (A : Spectrum.{0}) (n m : ℕ) (a : LoopAt A n m)
    (hd : excessDegree n + m + 2 = n+(tailStart n + m)) :
    value (A := A) hd a = atTail A n m a := by
  rw [value,dite_eq_left (by omega)]
  unfold high
  have h : 2 ≤ excessDegree n + m + 2 := by omega
  have eq : (dimensions hd h).choose = m :=
    (Nat.add_left_cancel (dimensions hd h).choose_spec.1).symm
  simp only [eq]
  rfl

lemma value_next (hd : d = n+r) (a : CubicalLoop d (A.stage r)) :
    value (A := A) (congrArg Nat.succ hd) (advance A r a) = value (A := A) hd a := by
  by_cases h : 2 ≤ d
  · obtain ⟨m,rfl,rfl⟩ := dimensions hd h
    rw [value_tail A n (m+1),value_tail A n m]
    unfold atTail
    erw [← clNext (E := A) (j := n) (m := m) a,← ConcreteCategory.comp_apply,colimit.w]
  · rw [value.eq_1 (A := A) hd,dite_eq_right h]

lemma value_hom {d r : ℕ} (hd : d = n+r) {a b : CubicalLoop d (A.stage r)}
    (h : GenLoop.Homotopic a b) : value (A := A) hd a = value (A := A) hd b := by
  by_cases l : 2 ≤ d
  · obtain ⟨m,rfl,rfl⟩ := dimensions hd l
    rw [value_tail A n m,value_tail A n m]
    exact congrArg (colimit.ι (stablePiDiagram A n) m) (Quotient.sound h)
  rw [← value_next hd a,← value_next hd b]
  exact value_hom (r := r+1) (congrArg Nat.succ hd) (mapLoop_homotopic (A.structureMap r) (suspendLoop_homotopic h))
termination_by 2-d
decreasing_by omega

lemma value_map {d r : ℕ} (F : A ⟶ B) (hd : d = n+r) (a : CubicalLoop d (A.stage r)) :
    (stablePiFunctor n).map F (value (A := A) hd a) =
      value (A := B) hd (mapLoop (F.level r) a) := by
  by_cases l : 2 ≤ d
  · obtain ⟨m,rfl,rfl⟩ := dimensions hd l
    rw [value_tail A n m,value_tail B n m]
    change colimMap (stablePiNatTrans F n) (colimit.ι (stablePiDiagram A n) m _) = _
    rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply]
    rfl
  rw [← value_next hd a,← value_next hd (mapLoop _ a),advanceMap]
  exact value_map F (congrArg Nat.succ hd) (advance A r a)
termination_by 2-d
decreasing_by omega

lemma value_split {d r : ℕ} (hd : d = n+r) {a b c : CubicalLoop d (A.stage r)} {j : Fin d}
    (h : Split j a b c) :
    value (A := A) hd c = value (A := A) hd a + value (A := A) hd b := by
  by_cases l : 2 ≤ d
  · obtain ⟨m,rfl,rfl⟩ := dimensions hd l
    rw [value_tail A n m,value_tail A n m,value_tail A n m,add_comm]
    unfold atTail
    refine Eq.trans ?_ (map_add (colimit.ι (stablePiDiagram A n) m).hom (cl (E := A) (j := n) (m := m) b) (cl (E := A) (j := n) (m := m) a))
    apply congrArg (colimit.ι (stablePiDiagram A n) m)
    exact (Quotient.sound (split_hom h)).trans (HomotopyGroup.mul_spec (i := j) (p := b) (q := a)).symm
  rw [← value_next hd a,← value_next hd b,← value_next hd c]
  apply value_split (r := r+1) (d := d+1) (j := j.castSucc)
  intro v
  let f := ThomLabels.timeMap (A.structureMap r) (v (Fin.last d))
  constructor
  · intro e
    obtain ⟨hb,hc⟩ := (h (Fin.init v)).1 e
    exact ⟨(congrArg f.hom hb).trans f.point_eq,congrArg f.hom hc⟩
  · intro e
    obtain ⟨ha,hc⟩ := (h (Fin.init v)).2 e
    exact ⟨(congrArg f.hom ha).trans f.point_eq,congrArg f.hom hc⟩
termination_by 2-d
decreasing_by omega

end Colimit

open Topology
open FramedCollapseSpec (S)
open private lineCoord lineCoord_mono lineCoord_surj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

def axis : Ioo (0:I) 1 ≃o ℝ :=
  StrictMono.orderIsoOfSurjective lineCoord lineCoord_mono lineCoord_surj

def inside (x : V d) : Box d := fun i => (axis.symm (x i)).val

lemma inside_open (d : ℕ) : IsOpenEmbedding (@inside d) :=
  IsOpenEmbedding.piMap (fun _ : Fin d =>
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp axis.symm.toHomeomorph.isOpenEmbedding)

lemma cube_cases (x : Box d) : x ∈ Cube.boundary (Fin d) ∨ ∃ v, x = inside v := by
  by_cases h : x ∈ Cube.boundary (Fin d)
  · exact .inl h
  let t (i : Fin d) : Ioo (0:I) 1 :=
    ⟨x i,lt_of_le_of_ne bot_le fun e => h ⟨i,.inl e.symm⟩,
      lt_of_le_of_ne le_top fun e => h ⟨i,.inr e⟩⟩
  exact .inr ⟨fun i => axis (t i),funext fun i =>
    congrArg Subtype.val (axis.symm_apply_apply (t i)).symm⟩

lemma boundary_out (x : Box d) (h : x ∈ Cube.boundary (Fin d)) :
    x ∉ range (@inside d) := by
  rintro ⟨v,rfl⟩
  obtain ⟨i,h⟩ := h
  exact h.elim (axis.symm (v i)).property.1.ne' (axis.symm (v i)).property.2.ne

def sphereMap (d : ℕ) : C(Box d, S d) :=
  let h := ComplexThomCubes.collapse _ (inside_open d)
  ⟨h.choose,h.choose_spec.1⟩

lemma sphere_inside (v : V d) : sphereMap d (inside v) = ↑v :=
  (ComplexThomCubes.collapse _ (inside_open d)).choose_spec.2.1 v

lemma sphere_boundary (x : Box d) (h : x ∈ Cube.boundary (Fin d)) :
    sphereMap d x = ∞ :=
  (ComplexThomCubes.collapse _ (inside_open d)).choose_spec.2.2 x (boundary_out x h)

def cube (f : C(S d,W)) (hf : f ∞ = W.point) : CubicalLoop d W :=
  ⟨f.comp (sphereMap d),fun x hx => (congrArg f (sphere_boundary x hx)).trans hf⟩

lemma cube_inside (f : C(S d,W)) (hf : f ∞ = W.point) (v : V d) :
    cube f hf (inside v) = f ↑v := congrArg f (sphere_inside v)

lemma cube_hom {f g : C(S d,W)} (hf : f ∞ = W.point) (hg : g ∞ = W.point)
    (h : f.HomotopicRel g {∞}) : GenLoop.Homotopic (cube f hf) (cube g hg) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun p => H (p.1,sphereMap d p.2)
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk ((sphereMap d).continuous.comp continuous_snd))
            map_zero_left := fun x => H.apply_zero _
            map_one_left := fun x => H.apply_one _
            prop' := fun t x hx => H.prop t _ (sphere_boundary x hx) }⟩

lemma cube_split {j : Fin d} {a b c : CubicalLoop d W}
    (h : ∀ v : V d, (0 ≤ v j → a (inside v) = W.point) ∧
      (v j ≤ 0 → b (inside v) = W.point) ∧
      c (inside v) = if v j < 0 then a (inside v) else b (inside v)) :
    Split j a b c := by
  intro x
  rcases cube_cases x with hx|⟨v,rfl⟩
  · simp [GenLoop.boundary a x hx,GenLoop.boundary b x hx,GenLoop.boundary c x hx]
  let t : Ioo (0:I) 1 := ⟨⟨1/2,by constructor <;> norm_num⟩,
    show (0:ℝ) < 1/2 by norm_num,show (1:ℝ)/2 < 1 by norm_num⟩
  have ht : axis t = 0 := by
    change (2*((1:ℝ)/2)-1)/((1/2)*(1-1/2)) = 0
    norm_num
  obtain ⟨ha,hb,hc⟩ := h v
  constructor
  · intro l
    have e := axis.monotone (show axis.symm (v j) ≤ t from l)
    rw [axis.apply_symm_apply,ht] at e
    refine ⟨hb e,?_⟩
    rw [hc]
    split
    · rfl
    · rw [hb e,ha (by linarith)]
  · intro l
    have e := axis.monotone (show t ≤ axis.symm (v j) from l)
    rw [axis.apply_symm_apply,ht] at e
    exact ⟨ha e,hc.trans (ite_eq_right (not_lt.mpr e))⟩

variable {E} {G : StructureGroup} {n r q : ℕ}

abbrev Inclusions (G : StructureGroup) (E : SequentialSpectrum.{0}) :=
  ∀ r q, Admissible G r q → BasedMap (stage G r q) (E.obj.stage r)

variable (J : Inclusions G E)

def stageLoop (s : Stage G n X) : CubicalLoop s.d ((spectrum E X).stage s.r) :=
  mapLoop (ThomLabels.smashMap (J s.r s.q s.ok) (TheoriesSpec.plusMap s.i))
    (cube s.rep.f s.rep.based)

def stageValue (s : Stage G n X) : stablePi (spectrum E X) n :=
  value (A := spectrum E X) s.size (stageLoop J s)

theorem post_value (u : C(X,Y)) (s : Stage G n X) :
    (stablePiFunctor n).map (labels E u) (stageValue J s) = stageValue J (s.post u) := by
  refine (value_map (A := spectrum E X) (B := spectrum E Y) (labels E u) s.size
    (stageLoop J s)).trans ?_
  apply congrArg (value (A := spectrum E Y) s.size)
  apply GenLoop.ext
  intro x
  let i := ThomLabels.smashMap (J s.r s.q s.ok) (TheoriesSpec.plusMap s.i)
  let k := ThomLabels.smashMap (J s.r s.q s.ok) (TheoriesSpec.plusMap (u.comp s.i))
  change (labels E u).level s.r (i (s.rep.f (sphereMap s.d x))) =
    k (s.rep.f (sphereMap s.d x))
  obtain ⟨⟨a,b⟩,h⟩ := Quot.exists_rep (s.rep.f (sphereMap s.d x))
  rw [← h]
  cases b <;> rfl

theorem stage_pinch (K : Labels) (i : C(K.K,X)) (hd : d = n+r) (a : Admissible G r q)
    (j : Fin d) (f g p : Map G r q d K.K)
    (h : ∀ v : V d,
      (0 ≤ v j → f.f ↑v = (Target G r q K.K).point) ∧
      (v j ≤ 0 → g.f ↑v = (Target G r q K.K).point) ∧
      p.f ↑v = if v j < 0 then f.f ↑v else g.f ↑v) :
    stageValue J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,p⟩ =
    stageValue J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ +
    stageValue J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,g⟩ := by
  apply value_split (j := j)
  apply cube_split
  intro v
  let b := ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)
  change (0 ≤ v j → b (f.f (sphereMap d (inside v))) = _) ∧
    (v j ≤ 0 → b (g.f (sphereMap d (inside v))) = _) ∧
    b (p.f (sphereMap d (inside v))) =
      if v j < 0 then b (f.f (sphereMap d (inside v))) else b (g.f (sphereMap d (inside v)))
  rw [sphere_inside,(h v).2.2,apply_ite b.hom]
  exact ⟨fun e => (congrArg b.hom ((h v).1 e)).trans b.point_eq,
    fun e => (congrArg b.hom ((h v).2.1 e)).trans b.point_eq,rfl⟩

/-- The parity of reversing the normal coordinates is floor(r/2) mod 2.
In MU each pair of successive loop coordinates occurs in reverse order. -/
def corrected (s : Stage G n X) : stablePi (spectrum E X) n :=
  if Even (s.r/2) then stageValue J s else -stageValue J s

def Compatible : Prop :=
  ∀ {n} {X : TopCat.{0}} [CWStructure X] {s t : Stage G n X},
    Step G n X s t → corrected J s = corrected J t

def induced (h : Compatible J) : Stem G n X → stablePi (spectrum E X) n :=
  Quot.lift (corrected J) (fun _ _ e => h e)

theorem assemble (H : ∀ G, G ≠ .framed → ∃ E, Model G E ∧
    ∃ (J : Inclusions G E) (h : Compatible J),
      ∀ n (X : TopCat.{0}) [CWStructure X],
        Function.Bijective (induced (n := n) (X := X) J h)) : stableComparison := by
  intro G hg
  obtain ⟨E,hE,J,h,b⟩ := H G hg
  refine ⟨E,hE,steps E,fun n X _ => Equiv.ofBijective _ (b n X),labeled E,?_,?_⟩
  · rintro n X _ x y z ⟨K,i,r,q,d,hd,a,j,f,g,p,rfl,rfl,rfl,hp⟩
    change corrected J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,p⟩ =
      corrected J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ +
      corrected J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,g⟩
    simp only [corrected,stage_pinch J K i hd a j f g p hp]
    split <;> simp [add_comm]
  · intro X Y _ _ u
    refine ⟨labels E u,labels_apply E u,fun n s => ?_⟩
    change (stablePiFunctor n).map (labels E u) (corrected J s) = corrected J (s.post u)
    unfold corrected
    change (stablePiFunctor n).map (labels E u) _ =
      if Even (s.r/2) then stageValue J (s.post u) else -stageValue J (s.post u)
    split
    · exact post_value J u s
    · exact (map_neg ((stablePiFunctor n).map (labels E u)).hom _).trans
        (congrArg Neg.neg (post_value J u s))


/-- At cofinally many levels, finite data give all cubes and detect homotopies.
The last condition transports the finite data along the diagram. -/
structure FiniteLevels (J : Inclusions G E) (n : ℕ) (X : TopCat.{0}) [CWStructure X] where
  good : ℕ → Prop
  cofinal : ∀ m, ∃ k, m ≤ k ∧ good k
  read : ∀ k, (stablePiDiagram (spectrum E X) n).obj k → Stem G n X → Prop
  lift : ∀ k, good k → ∀ a, ∃ x, read k a x
  unique : ∀ k, good k → ∀ a x y, read k a x → read k a y → x = y
  present : ∀ s : Stage G n X, ∃ k, good k ∧ ∃ a, read k a (entry s) ∧
    colimit.ι (stablePiDiagram (spectrum E X) n) k a = corrected J s
  evaluate : ∀ k, good k → ∀ a x, read k a x → ∃ s : Stage G n X, entry s = x ∧
    colimit.ι (stablePiDiagram (spectrum E X) n) k a = corrected J s
  push : ∀ k l, good k → good l → ∀ (i : k ⟶ l) a x, read k a x →
    read l ((stablePiDiagram (spectrum E X) n).map i a) x

theorem bijective (h : Compatible J) (L : FiniteLevels J n X) :
    Function.Bijective (induced (n := n) (X := X) J h) := by
  let D := stablePiDiagram (spectrum E X) n
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | h s =>
      induction y using Quot.inductionOn with
      | h t =>
        intro e
        obtain ⟨k,hk,a,ha,ea⟩ := L.present s
        obtain ⟨l,hl,b,hb,eb⟩ := L.present t
        have eq : colimit.ι D k a = colimit.ι D l b := ea.trans (e.trans eb.symm)
        obtain ⟨m,i,j,em⟩ := Concrete.colimit_exists_of_rep_eq D a b eq
        obtain ⟨p,u,hp⟩ := L.cofinal m
        have ep : D.map (i ≫ homOfLE u) a = D.map (j ≫ homOfLE u) b := by
          rw [Functor.map_comp,Functor.map_comp,ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply,em]
        have hs := L.push k p hk hp (i ≫ homOfLE u) a _ ha
        have ht := L.push l p hl hp (j ≫ homOfLE u) b _ hb
        exact L.unique p hp _ _ _ hs (ep.symm ▸ ht)
  · intro z
    obtain ⟨m,a,rfl⟩ := Concrete.colimit_exists_rep D z
    obtain ⟨k,u,hk⟩ := L.cofinal m
    obtain ⟨x,hx⟩ := L.lift k hk (D.map (homOfLE u) a)
    obtain ⟨s,rfl,hs⟩ := L.evaluate k hk _ _ hx
    refine ⟨entry s,hs.symm.trans ?_⟩
    rw [← ConcreteCategory.comp_apply,colimit.w]

theorem path_value {K : Labels} (i : C(K.K,X)) (hd : d = n+r) (a : Admissible G r q)
    {f g : Map G r q d K.K} (h : f.f.HomotopicRel g.f {∞}) :
    stageValue J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ =
    stageValue J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,g⟩ :=
  value_hom (A := spectrum E X) hd (mapLoop_homotopic
    (ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)) (cube_hom f.based g.based h))

theorem label_value {K L : Labels} (i : C(L.K,X)) (hd : d = n+r) (a : Admissible G r q)
    {f : Map G r q d K.K} {g : Map G r q d L.K} (u : C(K.K,L.K)) (h : LabelsMap u f g) :
    stageValue J (n := n) (X := X) ⟨K,i.comp u,r,q,d,hd,a,f⟩ =
    stageValue J (n := n) (X := X) ⟨L,i,r,q,d,hd,a,g⟩ := by
  apply congrArg (value (A := spectrum E X) hd)
  apply GenLoop.ext
  intro x
  let b := ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)
  let c := ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap (i.comp u))
  change c (f.f (sphereMap d x)) = b (g.f (sphereMap d x))
  rw [PTTransitions.label_eq a h]
  obtain ⟨⟨p,t⟩,e⟩ := Quot.exists_rep (f.f (sphereMap d x))
  rw [← e]
  cases t <;> rfl

lemma sphere_quotient (hd : 0 < d) : IsQuotientMap (sphereMap d) := by
  apply (sphereMap d).continuous.isClosedMap.isQuotientMap (sphereMap d).continuous
  intro z
  cases z with
  | none => exact ⟨0,sphere_boundary _ ⟨⟨0,hd⟩,.inl rfl⟩⟩
  | some v => exact ⟨inside v,sphere_inside v⟩

def onSphere (a : CubicalLoop d W) : S d → W
  | none => W.point
  | some v => a (inside v)

lemma onSphere_apply (a : CubicalLoop d W) (x : Box d) :
    onSphere a (sphereMap d x) = a x := by
  rcases cube_cases x with h|⟨v,rfl⟩
  · rw [sphere_boundary _ h,GenLoop.boundary a _ h]
    rfl
  · rw [sphere_inside]
    rfl

lemma cube_surj (hd : 0 < d) (a : CubicalLoop d W) :
    ∃ (f : C(S d,W)) (h : f ∞ = W.point), cube f h = a := by
  have hc : Continuous (onSphere a) := by
    apply (sphere_quotient hd).continuous_iff.mpr
    exact a.val.continuous.congr (fun x => (onSphere_apply a x).symm)
  exact ⟨⟨_,hc⟩,rfl,GenLoop.ext _ _ (onSphere_apply a)⟩

lemma cube_reflect (hd : 0 < d) {f g : C(S d,W)} (hf : f ∞ = W.point)
    (hg : g ∞ = W.point) (h : GenLoop.Homotopic (cube f hf) (cube g hg)) :
    f.HomotopicRel g {∞} := by
  obtain ⟨H⟩ := h
  let F : I × S d → W := fun p => Option.elim p.2 W.point (fun v => H (p.1,inside v))
  let Q := Prod.map (id : I → I) (sphereMap d)
  have cq : Continuous Q := continuous_id.prodMap (sphereMap d).continuous
  have q : IsQuotientMap Q := cq.isClosedMap.isQuotientMap cq
    (Function.surjective_id.prodMap (sphere_quotient hd).surjective)
  have c : Continuous F := by
    apply q.continuous_iff.mpr
    apply H.continuous.congr
    rintro ⟨t,x⟩
    change H (t,x) = Option.elim (sphereMap d x) W.point (fun v => H (t,inside v))
    rcases cube_cases x with h|⟨v,rfl⟩
    · rw [sphere_boundary _ h]
      exact (H.eq_fst t h).trans (GenLoop.boundary (cube f hf) x h)
    · rw [sphere_inside]
      rfl
  refine ⟨{ toFun := F, continuous_toFun := c, map_zero_left := ?_, map_one_left := ?_,
            prop' := ?_ }⟩
  · intro x
    cases x with
    | none => exact hf.symm
    | some v => exact (H.apply_zero (inside v)).trans (cube_inside f hf v)
  · intro x
    cases x with
    | none => exact hg.symm
    | some v => exact (H.apply_one (inside v)).trans (cube_inside g hg v)
  · rintro t x rfl
    exact hf.symm

section Reduction
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open StructuredZeroCore
variable {F : Type} [RCLike F] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame F r N × JointTopology.Bundles.Frames.Std F r → T r N}

def Captures (J : Inclusions G E) (r : ℕ) : Prop :=
  ∀ (X : TopCat.{0}) [CWStructure X] (Z : Type) [TopologicalSpace Z] [CompactSpace Z]
    (f : C(Z,(spectrum E X).stage r)), ∃ (K : Labels) (i : C(K.K,X)) (q : ℕ)
    (a : Admissible G r q) (g : C(Z,Target G r q K.K)),
      let b := ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)
      IsEmbedding b.hom ∧ ∀ z, b (g z) = f z

lemma stage_embedding (a : Admissible G r q) (ha : Function.Injective (J r q a).hom)
    (K : Labels) (i : C(K.K,X)) (hi : Function.Injective i) :
    IsEmbedding (ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)).hom := by
  let W := stage G r q
  let B := Spaces.plus K.K
  let : CompactSpace W := stage_compact G r q
  let : T2Space W := stage_haus G r q
  let : CompactSpace B := inferInstanceAs (CompactSpace (K.K ⊕ PUnit))
  let : T2Space B := inferInstanceAs (T2Space (K.K ⊕ PUnit))
  let : T2Space (smash W B) := (smashFacts W B).2
  let : CompactSpace (smash W B) :=
    (show Function.Surjective (fun p : W × B => smashPoint W B p.1 p.2) from
      fun z => Quot.exists_rep z).compactSpace (smashFacts W B).1
  apply ThomLabels.embedCompact ((ThomLabels.tensorSeq E (ThomLabels.full X)).property r)
  apply ThomLabels.smashInj _ _ ha
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (hi (Sum.inl.inj e))
  · cases e
  · cases e
  · rfl

lemma capture_tower (A : Tower F T ev) (red : A.finiteReduction) (k : ℕ)
    (hr : E.obj.stage r = A.level k)
    (exhaust : ∀ N, ∃ q, ∃ a : Admissible G r q, Function.Injective (J r q a).hom ∧
      ∀ p, ∃ z, HEq (J r q a z) ((A.U k).inc N p)) :
    Captures J r := by
  intro X _ Z _ _ f
  have transfer (B C : BasedSpace.{0}) (h : B = C) :
      ∃ b : BasedMap B C, Function.Injective b.hom ∧ ∀ x, HEq (b x) x := by
    subst C
    exact ⟨BasedMap.id _,Function.injective_id,fun _ => HEq.rfl⟩
  obtain ⟨b,hb,eb⟩ := transfer _ _ hr
  let m := ThomLabels.smashMap b (BasedMap.id (Spaces.plus X))
  have inj : Function.Injective m.hom := ThomLabels.smashInj _ _ hb Function.injective_id
  obtain ⟨N,B,hB,u,_,hu,g,hg⟩ :=
    ThomLabels.reduction A red k X Z (m.hom.comp f)
  obtain ⟨q,a,ha,cov⟩ := exhaust N
  let K : Labels := ⟨TopCat.of B.carrier,ThomLabels.compactCarrier B hB,
    inferInstanceAs (T2Space B.carrier)⟩
  let i : C(K.K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let w := ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)
  have hw : IsEmbedding w.hom := stage_embedding J a ha K i Subtype.val_injective
  have lift (z : Z) : ∃ y, w y = f z := by
    obtain ⟨⟨p,t⟩,e⟩ := Quot.exists_rep (g z)
    have e' : u (smashPoint _ _ p t) = m (f z) := (congrArg u.hom e).trans (hg z)
    cases t with
    | inl x =>
      obtain ⟨v,hv⟩ := cov p
      refine ⟨smashPoint _ _ v (Sum.inl x),inj ?_⟩
      rw [← e',hu]
      exact congrArg (fun y => smashPoint (A.level k) (Spaces.plus X) y (Sum.inl x.val))
        (eq_of_heq ((eb _).trans hv))
    | inr x =>
      refine ⟨_,w.point_eq.trans (inj ?_)⟩
      cases x
      erw [← e',smash_base (W := compactify (T k N)) (Z := Spaces.plus (TopCat.of B.carrier)) p _ (.inr rfl),u.point_eq,m.point_eq]
  choose y hy using lift
  exact ⟨K,i,q,a,⟨y,hw.continuous_iff.mpr (f.continuous.congr fun z => (hy z).symm)⟩,hw,hy⟩
end Reduction

lemma lift_cube (h : Captures J r) (hd : d = n+r) (hd' : 0 < d)
    (a : CubicalLoop d ((spectrum E X).stage r)) :
    ∃ (K : Labels) (i : C(K.K,X)) (q : ℕ) (ok : Admissible G r q)
      (g : Map G r q d K.K),
      stageLoop J (n := n) (X := X) ⟨K,i,r,q,d,hd,ok,g⟩ = a := by
  obtain ⟨f,hf,rfl⟩ := cube_surj hd' a
  obtain ⟨K,i,q,ok,g,hb,he⟩ := h X (S d) f
  let b := ThomLabels.smashMap (J r q ok) (TheoriesSpec.plusMap i)
  have base : g ∞ = (Target G r q K.K).point :=
    hb.injective ((he ∞).trans (hf.trans b.point_eq.symm))
  exact ⟨K,i,q,ok,⟨g,base⟩,GenLoop.ext _ _ (fun x => he (sphereMap d x))⟩

def moveBased {A B : BasedSpace.{0}} (h : A = B) : BasedMap A B := by
  subst B
  exact BasedMap.id _

lemma moveBased_heq {A B : BasedSpace.{0}} (h : A = B) (x : A) :
    HEq (moveBased h x) x := by subst B; rfl

lemma moveBased_inj {A B : BasedSpace.{0}} (h : A = B) :
    Function.Injective (moveBased h).hom := by subst B; exact Function.injective_id

section Towers
variable {F : Type} [RCLike F] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame F r N × JointTopology.Bundles.Frames.Std F r → T r N}

def towerMap (A : Tower F T ev) (k N : ℕ) :
    BasedMap (compactify (T k N)) (A.level k) :=
  ⟨⟨_,((A.U k).emb N).continuous⟩,A.basedInc k N⟩

lemma larger (A : Tower F T ev) (k : ℕ) {N M : ℕ} (h : N ≤ M)
    (p : OnePoint (T k N)) : ∃ v, (A.U k).inc M v = (A.U k).inc N p := by
  induction M,h using Nat.le_induction with
  | base => exact ⟨p,rfl⟩
  | succ M _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨_,((A.U k).compat M v).trans hv⟩

def soMaps (A : SOtower) (e : ∀ r, E.obj.stage r = A.level r) : Inclusions .SO E :=
  fun r q _ => (moveBased (e r).symm).comp (towerMap A r q)

lemma soCaptures (A : SOtower) (red : A.finiteReduction)
    (e : ∀ r, E.obj.stage r = A.level r) (r : ℕ) : Captures (soMaps A e) r := by
  apply capture_tower _ A red r (e r)
  intro N
  refine ⟨N+r,⟨by simp,by omega,by simp⟩,
    (moveBased_inj (e r).symm).comp ((A.U r).emb (N+r)).injective,?_⟩
  intro p
  obtain ⟨v,hv⟩ := larger A r (Nat.le_add_right N r) p
  exact ⟨v,(moveBased_heq (e r).symm _).trans (heq_of_eq hv)⟩

def uMaps (A : Utower) (e : ∀ k, E.obj.stage (2*k) = A.level k) : Inclusions .U E :=
  fun r q a =>
    let eq : E.obj.stage r = A.level (r/2) :=
      (congrArg E.obj.stage (Nat.mul_div_cancel' (Even.two_dvd ((a.2.2 rfl).1))).symm).trans (e _)
    (moveBased eq.symm).comp (towerMap A (r/2) (q/2))

lemma uCaptures (A : Utower) (red : A.finiteReduction)
    (e : ∀ k, E.obj.stage (2*k) = A.level k) (k : ℕ) : Captures (uMaps A e) (2*k) := by
  apply capture_tower _ A red k (e k)
  intro N
  refine ⟨2*(N+k),⟨by simp,by omega,fun _ => ⟨even_two_mul _,even_two_mul _⟩⟩,?_⟩
  constructor
  · exact (moveBased_inj _).comp ((A.U _).emb _).injective
  intro p
  have aux (s t : ℕ) (hs : s = k) (ht : N ≤ t) :
      ∃ v, HEq ((A.U s).inc t v) ((A.U k).inc N p) := by
    subst s
    obtain ⟨v,hv⟩ := larger A k ht p
    exact ⟨v,heq_of_eq hv⟩
  obtain ⟨v,hv⟩ := aux (2*k/2) (2*(N+k)/2) (by omega) (by omega)
  exact ⟨v,(moveBased_heq _ _).trans hv⟩
end Towers

section Real
open StructuredZeroCore StructuredPerturbation ThomRingSpec
open JointTopology.Bundles JointTopology.Bundles.Grass JointGeometry.UniversalBundle

lemma same_total (a b : Frame ℝ r q) (v w : V r) :
    matrixEval (a,v) = matrixEval (b,w) ↔
    (evaluate (a,v) : Ototal r q) = evaluate (b,w) := by
  constructor
  · intro h
    have e : matrixBase a = matrixBase b := congrArg (fun z => z.val.1) h
    have ev : truncOp a v = truncOp b w := congrArg (fun z => z.val.2) h
    apply (Models.standard ℝ r q).ext
    · exact trunc_span a b (by rw [← matrix_plane,← matrix_plane,e])
    · change a.eval v = b.eval w
      rw [← trunc_pad,← trunc_pad,ev]
  · intro h
    have e : spanMap a = spanMap b := congrArg Grass.Tautological.base h
    refine Subtype.ext (Prod.ext (projector_ext_of_plane ?_)
      (funext fun i => congrArg (fun z : Ototal r q => z.vector.val i.val) h))
    change plane (matrixBase a) = plane (matrixBase b)
    rw [matrix_plane,matrix_plane]
    have eq : LinearMap.range a.eval = LinearMap.range b.eval :=
      congrArg Plane.space e
    have trunc (c : Frame ℝ r q) :
        LinearMap.range (truncOp c).toLinearMap =
          Submodule.map (LinearMap.funLeft ℝ ℝ (Fin.val : Fin q → ℕ)) (LinearMap.range c.eval) := by
      rw [← LinearMap.range_comp]
      rfl
    rw [trunc,trunc,eq]

lemma real_total_equiv (A : Otower) (r q : ℕ) :
    ∃ e : RealTotal r q ≃ₜ Ototal r q, ∀ (a : Frame ℝ r q) v,
      e (matrixEval (a,v)) = evaluate (a,v) := by
  let := real_lc (r := r) (q := q)
  let D := oPresentation r q
  let B := Models.standard ℝ r q
  have sur : Function.Surjective B.ev := evaluationSurj B Charts.span_surjective
  have closed : IsClosedMap B.ev := (properEvaluation B (A.haus r q)).isClosedMap
  choose s hs using D.surj
  let f : RealTotal r q → Ototal r q := B.ev ∘ s
  have ef (p) : f (D.ev p) = B.ev p :=
    (same_total _ _ _ _).mp (hs (D.ev p))
  have inj : Function.Injective f := by
    intro x y h
    exact (hs x).symm.trans (((same_total _ _ _ _).mpr h).trans (hs y))
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨p,rfl⟩ := sur x
    exact ⟨_,ef p⟩
  have cont : Continuous f := by
    apply (D.closed.isQuotientMap D.cev D.surj).continuous_iff.mpr
    exact B.ce.congr fun p => (ef p).symm
  have cf : IsClosedMap f := by
    intro S hS
    have im : f '' S = B.ev '' (D.ev ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨s x,show D.ev (s x) ∈ S by rw [hs]; exact hx,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,hp,ef p⟩
    rw [im]
    exact closed _ (hS.preimage D.cev)
  exact ⟨(Equiv.ofBijective f ⟨inj,surj⟩).toHomeomorphOfContinuousClosed cont cf,
    fun a v => ef (a,v)⟩

def diskEquiv (A : Otower) (r q : ℕ) : stage .O r q ≃ₜ compactify (Ototal r q) :=
  (real_homeo r q).choose.trans (real_total_equiv A r q).choose.onePointCongr

def diskMap (A : Otower) (r q : ℕ) : BasedMap (stage .O r q) (compactify (Ototal r q)) :=
  ⟨⟨_,(diskEquiv A r q).continuous⟩,by
    change (real_total_equiv A r q).choose.onePointCongr
      ((real_homeo r q).choose (basepoint _)) = ∞
    rw [(real_homeo r q).choose_spec.1]
    rfl⟩

def oMaps (A : Otower) (e : ∀ r, E.obj.stage r = A.level r) : Inclusions .O E :=
  fun r q _ => (moveBased (e r).symm).comp ((towerMap A r q).comp (diskMap A r q))

lemma oCaptures (A : Otower) (red : A.finiteReduction)
    (e : ∀ r, E.obj.stage r = A.level r) (r : ℕ) : Captures (oMaps A e) r := by
  apply capture_tower _ A red r (e r)
  intro N
  refine ⟨N+r,⟨by simp,by omega,by simp⟩,
    (moveBased_inj (e r).symm).comp (((A.U r).emb (N+r)).injective.comp
      (diskEquiv A r (N+r)).injective),?_⟩
  intro p
  obtain ⟨v,hv⟩ := larger A r (Nat.le_add_right N r) p
  obtain ⟨x,rfl⟩ := (diskEquiv A r (N+r)).surjective v
  exact ⟨x,(moveBased_heq (e r).symm _).trans (heq_of_eq hv)⟩
end Real

def Covers (J : Inclusions G E) : Prop :=
  ∀ r, (G = .U → Even r) → Captures J r

theorem stage_onto (c : Covers J) (n : ℕ) (X : TopCat.{0}) [CWStructure X] :
    Function.Surjective (stageValue (X := X) (n := n) J) := by
  let D := stablePiDiagram (spectrum E X) n
  intro z
  obtain ⟨m,a,rfl⟩ := Concrete.colimit_exists_rep D z
  let k := m + (tailStart n + m)
  have hk : m ≤ k := Nat.le_add_right _ _
  have cap := c (tailStart n+k) (fun _ => ⟨tailStart n+m,by unfold k; omega⟩)
  have dim : excessDegree n + k + 2 = n + (tailStart n+k) := by
    have := tail_degree n k
    omega
  suffices ∀ b : D.obj k, ∃ s : Stage G n X, stageValue J s = colimit.ι D k b by
    obtain ⟨s,e⟩ := this (D.map (homOfLE hk) a)
    exact ⟨s,e.trans (by rw [← ConcreteCategory.comp_apply,colimit.w])⟩
  rintro ⟨b⟩
  obtain ⟨K,i,q,ok,g,he⟩ := lift_cube (X := X) J cap dim (by omega) b
  refine ⟨⟨K,i,_,q,_,dim,ok,g⟩,?_⟩
  unfold stageValue
  dsimp only
  rw [he,value_tail]
  rfl

theorem representations (G : StructureGroup) (hg : G ≠ .framed) :
    ∃ E, Model G E ∧ ∃ J : Inclusions G E, Covers J ∧
      ∀ n (X : TopCat.{0}) [CWStructure X],
        Function.Surjective (stageValue (n := n) (X := X) J) := by
  obtain ⟨E,hE⟩ := models G hg
  refine ⟨E,hE,?_⟩
  suffices ∃ J : Inclusions G E, Covers J by
    obtain ⟨J,h⟩ := this
    exact ⟨J,h,stage_onto J h⟩
  cases G with
  | framed => exact (hg rfl).elim
  | SO =>
    obtain ⟨A,R,d,red,_,_,he,_⟩ := hE
    let e : ∀ r, E.obj.stage r = A.level r := fun r => congrArg (fun S => S.stage r) he
    exact ⟨soMaps A e,fun r _ => soCaptures A red e r⟩
  | O =>
    obtain ⟨A,R,d,red,_,_,he,_⟩ := hE
    let e : ∀ r, E.obj.stage r = A.level r := fun r => congrArg (fun S => S.stage r) he
    exact ⟨oMaps A e,fun r _ => oCaptures A red e r⟩
  | U =>
    obtain ⟨A,R,d,red,_,_,he,_⟩ := hE
    let e : ∀ k, E.obj.stage (2*k) = A.level k := fun k => (he k).1
    refine ⟨uMaps A e,?_⟩
    intro r hr
    obtain ⟨k,hk⟩ := hr rfl
    rw [hk,← two_mul]
    exact uCaptures A red e k

section Fixed
variable {K L : Labels} {p l : ℕ}

def realize (i : C(K.K,X)) (a : Admissible G r q) (f : Map G r q d K.K) :
    C(S d,(spectrum E X).stage r) :=
  (ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)).hom.comp f.f

lemma realize_base (i : C(K.K,X)) (a : Admissible G r q) (f : Map G r q d K.K) :
    realize J i a f ∞ = ((spectrum E X).stage r).point := by
  unfold realize
  erw [ContinuousMap.comp_apply,f.based,BasedMap.point_eq]
  rfl

def ExtendsStages (J : Inclusions G E) : Prop :=
  ∀ {r q d l : ℕ} {X : TopCat.{0}} [CWStructure X] {K : Labels}
    (i : C(K.K,X)) (a : Admissible G r q) (b : Admissible G r (q+l))
    (_ : G = .U → Even l) {f : Map G r q d K.K} {g : Map G r (q+l) d K.K},
    Include f g → realize J i a f = realize J i b g

lemma label_realize (i : C(L.K,X)) (a : Admissible G r q)
    {f : Map G r q d K.K} {g : Map G r q d L.K} (u : C(K.K,L.K)) (h : LabelsMap u f g) :
    realize J (i.comp u) a f = realize J i a g := by
  ext x
  unfold realize
  erw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,PTTransitions.label_eq a h]
  obtain ⟨⟨p,t⟩,e⟩ := Quot.exists_rep (f.f x)
  rw [← e]
  cases t <;> rfl

lemma enlarge (ex : ExtendsStages J) (hd : d = n+r) (a : Admissible G r q)
    (b : Admissible G r p) (le : q ≤ p) (i : C(K.K,X))
    (j : C(L.K,X)) (u : C(K.K,L.K)) (e : j.comp u = i) (f : Map G r q d K.K) :
    ∃ g : Map G r p d L.K, realize J i a f = realize J j b g ∧
      entry (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ = entry ⟨L,j,r,p,d,hd,b,g⟩ := by
  subst i
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  have hl : G = .U → Even l := fun e =>
    (Nat.even_add.mp (b.2.2 e).2).mp (a.2.2 e).2
  obtain ⟨v,hv⟩ := PTTransitions.inc_exists (K := K) a hl f
  obtain ⟨g,hg⟩ := PTTransitions.label_exists (K := K) (L := L) b u v
  exact ⟨g,(ex _ a b hl hv).trans (label_realize J j b u hg),
    (PTTransitions.inc_entry (K := K) _ hd a b hl hv).trans
      (PTTransitions.label_entry (K := K) (L := L) j hd b u hg)⟩

lemma same_value (ex : ExtendsStages J)
    (inj : ∀ r q a, Function.Injective (J r q a).hom)
    (hd : d = n+r) (a : Admissible G r q) (b : Admissible G r p)
    (i : C(K.K,X)) (j : C(L.K,X)) (f : Map G r q d K.K) (g : Map G r p d L.K)
    (h : realize J i a f = realize J j b g) :
    entry (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ = entry ⟨L,j,r,p,d,hd,b,g⟩ := by
  let S := range i ∪ range j
  have hs : IsCompact S := (isCompact_range i.continuous).union (isCompact_range j.continuous)
  let M : Labels := ⟨TopCat.of S,isCompact_iff_compactSpace.mp hs,inferInstanceAs (T2Space S)⟩
  let k : C(M.K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let u : C(K.K,M.K) := ⟨fun x => ⟨i x,Or.inl ⟨x,rfl⟩⟩,i.continuous.subtype_mk _⟩
  let v : C(L.K,M.K) := ⟨fun x => ⟨j x,Or.inr ⟨x,rfl⟩⟩,j.continuous.subtype_mk _⟩
  have c : Admissible G r (q+p) :=
    ⟨a.1,a.2.1.trans (Nat.le_add_right _ _),fun e =>
      ⟨(a.2.2 e).1,(a.2.2 e).2.add (b.2.2 e).2⟩⟩
  obtain ⟨f',hf,ef⟩ := enlarge J ex hd a c (Nat.le_add_right _ _) i k u rfl f
  obtain ⟨g',hg,eg⟩ := enlarge J ex hd b c (Nat.le_add_left _ _) j k v rfl g
  have eq : f'.f = g'.f := ContinuousMap.ext fun x =>
    (stage_embedding J c (inj _ _ _) M k Subtype.val_injective).injective
      (ContinuousMap.congr_fun (hf.symm.trans (h.trans hg)) x)
  exact ef.trans ((Quot.sound (Step.path (eq ▸ ContinuousMap.HomotopicRel.refl _))).trans eg.symm)

lemma fixed_rank (cap : Captures J r) (ex : ExtendsStages J)
    (inj : ∀ r q a, Function.Injective (J r q a).hom)
    (hd : d = n+r) (a : Admissible G r q) (b : Admissible G r p)
    (i : C(K.K,X)) (j : C(L.K,X)) (f : Map G r q d K.K) (g : Map G r p d L.K)
    (h : (realize J i a f).HomotopicRel (realize J j b g) {∞}) :
    entry (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ = entry ⟨L,j,r,p,d,hd,b,g⟩ := by
  obtain ⟨H⟩ := h
  obtain ⟨M,k,t,c,F,emb,e⟩ := cap X (I × S d) H.toContinuousMap
  let B := ThomLabels.smashMap (J r t c) (TheoriesSpec.plusMap k)
  have base (s : I) : F (s,∞) = (Target G r t M.K).point :=
    emb.injective ((e (s,∞)).trans ((H.eq_fst s (Set.mem_singleton _)).trans
      ((realize_base J i a f).trans B.point_eq.symm)))
  let z (s : I) : Map G r t d M.K :=
    ⟨⟨fun x => F (s,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,base s⟩
  have h₀ : realize J k c (z 0) = realize J i a f :=
    ContinuousMap.ext fun x => (e (0,x)).trans (H.apply_zero x)
  have h₁ : realize J k c (z 1) = realize J j b g :=
    ContinuousMap.ext fun x => (e (1,x)).trans (H.apply_one x)
  have path : (z 0).f.HomotopicRel (z 1).f {∞} := by
    refine ⟨{ toContinuousMap := F, map_zero_left := fun _ => rfl,
              map_one_left := fun _ => rfl, prop' := ?_ }⟩
    rintro s x rfl
    exact (base s).trans (base 0).symm
  exact (same_value J ex inj hd c a k i _ _ h₀).symm.trans
    ((Quot.sound (Step.path path)).trans (same_value J ex inj hd c b k j _ _ h₁))
end Fixed

section Charts
open StructuredZeroCore StructuredPerturbation NormalTransport NormalTransport.Stages
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames

def ChartExtension (J : Inclusions G E) : Prop :=
  ∀ {r q l} (a : Admissible G r q) (b : Admissible G r (q+l)) (hl : Room G l)
    (P : Grass G r q) (v : V q) (z : stage G r q), v ∈ P.space → Chart P v z →
    ∃ w, J r q a z = J r (q+l) b w ∧
      Chart ((widening q hl).change (selfDatum P)).plane (Fin.append v (0 : V l)) w

lemma extends_of_chart (h : ChartExtension J) : ExtendsStages J := by
  intro r q d l X _ K i a b hl f g inc
  let H : Room G l := ⟨hl,fun e => (a.1 e).elim⟩
  ext x
  cases x with
  | none => exact (realize_base J i a f).trans (realize_base J i b g).symm
  | some x =>
    let c := ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)
    let e := ThomLabels.smashMap (J r (q+l) b) (TheoriesSpec.plusMap i)
    change c (f.f ↑x) = e (g.f ↑x)
    by_cases eq : f.f ↑x = (Target G r q K.K).point
    · rw [(inc x).1 eq,eq,c.point_eq,e.point_eq]
    obtain ⟨P,v,t,hv⟩ := reads_exists a _ eq
    have gt := (inc x).2.2 _ (selfDatum P) _ ((widening q H).carries _) _ _ hv
    obtain ⟨mem,z,hz,ez⟩ := hv
    obtain ⟨w,ew,hw⟩ := h a b H P v z mem hz
    have eg := Result44.same_reads gt (show Reads (smashPoint (stage G r (q+l)) (Spaces.plus K.K)
      w (Sum.inl t)) _ _ _ from ⟨gt.1,w,hw,rfl⟩)
    rw [ez,eg]
    exact congrArg (fun y => smashPoint (E.obj.stage r) (Spaces.plus X) y (.inl (i t))) ew

variable {F : Type} [RCLike F] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame F r N × Std F r → T r N}

lemma extend_rep (A : Tower F T ev) {M N : ℕ} (le : N ≤ M) (a : Frame F r N) :
    ∃ b : Frame F r M, b.eval = a.eval ∧ ∀ v, A.rep a v = A.rep b v := by
  induction M,le using Nat.le_induction with
  | base => exact ⟨a,rfl,fun _ => rfl⟩
  | succ M _ ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨extend (by simp) b,hb,fun v => (he v).trans ?_⟩
    unfold Tower.rep
    rw [← A.step r M b v,(A.U r).compat]

lemma eval_pad {l : ℕ} (a : Frame F r q) (v : Std F r) :
    (fun i : Fin (q+l) => a.eval v i.val) =
      Fin.append (fun i : Fin q => a.eval v i.val) (0 : Std F l) := by
  funext i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j =>
    rw [Fin.append_right]
    exact (Stages.padded a).1 _ _ (by simp)

lemma so_chart (A : SOtower) (e : ∀ r, E.obj.stage r = A.level r) :
    ChartExtension (soMaps A e) := by
  intro r q l a b hl P v z _ hz
  obtain ⟨t,w,B,rfl,cols,pos,vec⟩ := hz
  obtain ⟨u,hu,eq⟩ := extend_rep A (Nat.le_add_right q l) t
  let i := widening q hl
  refine ⟨OnePoint.some (evaluateOriented (u,w)),congrArg (moveBased (e r).symm).hom (eq w),
    u,w,B.map (i.equiv P.space),rfl,?_,?_,?_⟩
  · intro j k
    change Fin.append (B j).val (0 : V l) k = u.eval _ k.val
    rw [hu,show (B j).val = _ from funext (cols j)]
    exact congrFun (eval_pad (l := l) t _).symm k
  · change P.sign ((B.map (i.equiv P.space)).map (i.equiv P.space).symm) = 1
    convert pos using 2
    ext j
    simp
  · intro k
    rw [hu,show v = _ from funext vec]
    exact congrFun (eval_pad (l := l) t w).symm k


open ThomRingSpec
open JointGeometry.UniversalBundle hiding onSphere

lemma disk_eval (A : Otower) (t : Frame ℝ r q) (w : V r) :
    diskMap A r q (diskClass JointGeometry.UniversalBundle.onSphere
      (shrinkReal (matrixEval (t,w)))) = OnePoint.some (evaluate (t,w)) := by
  change (real_total_equiv A r q).choose.onePointCongr
    ((real_homeo r q).choose (diskClass _ (shrinkReal _))) = _
  rw [(real_homeo r q).choose_spec.2]
  exact congrArg OnePoint.some ((real_total_equiv A r q).choose_spec t w)

lemma o_chart (A : Otower) (e : ∀ r, E.obj.stage r = A.level r) :
    ChartExtension (oMaps A e) := by
  intro r q l a b hl P v z hv hz
  obtain ⟨p,_,rfl,he,hv'⟩ := hz
  rw [he] at hv
  let x : RealTotal r q := ⟨(p.val.val.1,v),(memPlane _ _).mp hv⟩
  have hx : p = shrinkReal x := Subtype.ext (Subtype.ext (Prod.ext rfl hv'))
  obtain ⟨⟨t,w⟩,ht⟩ := matrixEval_surj x
  have planeEq : P.space = plane (matrixBase t) :=
    he.trans (congrArg (fun z : RealTotal r q => plane z.val.1) ht.symm)
  have vec : v = truncOp t w := congrArg (fun z => z.val.2) ht.symm
  obtain ⟨u,hu,eq⟩ := extend_rep A (Nat.le_add_right q l) t
  let y := matrixEval (u,w)
  have pad (m : V r) : truncOp u m = Fin.append (truncOp t m) (0 : V l) := by
    change (fun j : Fin (q+l) => u.eval m j.val) = _
    rw [hu]
    exact eval_pad t m
  refine ⟨diskClass JointGeometry.UniversalBundle.onSphere (shrinkReal y),?_,
    shrinkReal y,?_,rfl,?_,?_⟩
  · apply congrArg (moveBased (e r).symm).hom
    change towerMap A r q (diskMap A r q (diskClass _ p)) =
      towerMap A r (q+l) (diskMap A r (q+l) (diskClass _ (shrinkReal (matrixEval (u,w)))))
    rw [hx,← ht,disk_eval,disk_eval]
    exact eq w
  · intro h
    have k := round_len y
    change squaredLength (shrinkReal y).val.val.2 = 1 at h
    rw [h,sub_self] at k
    exact (inv_pos.mpr (show 0 < 1 + squaredLength y.val.2 by
      linarith [squaredLength_nonneg y.val.2])).ne k
  · change P.space.map (widening q hl).L = plane (matrixBase u)
    rw [planeEq,matrix_plane,matrix_plane,← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun m => (pad m).symm)
  · change (Real.sqrt (1+squaredLength (truncOp u w)))⁻¹ • (truncOp u w) = _
    rw [pad,vec]


lemma realify_extend {l : ℕ} (t : Frame ℂ r (q/2)) (v : Std ℂ r) :
    realify (q+l) (t.eval v) = Fin.append (realify q (t.eval v)) (0 : V l) := by
  funext i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j =>
    rw [Fin.append_right]
    have eq := (Stages.padded t).1 v ((Fin.natAdd q j).val/2) (by simp; omega)
    change t.eval v ((q+j.val)/2) = 0 at eq
    simp [realify,eq]

lemma u_chart (A : Utower) (e : ∀ k, E.obj.stage (2*k) = A.level k) :
    ChartExtension (uMaps A e) := by
  intro r q l a b hl P v z _ hz
  obtain ⟨p,rfl,he,rfl⟩ := hz
  obtain ⟨⟨t,w⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (r/2) (q/2)) Charts.span_surjective p
  obtain ⟨u,hu,eq⟩ := extend_rep A (show q/2 ≤ (q+l)/2 by omega) t
  refine ⟨OnePoint.some (evaluate (u,w)),?_,evaluate (u,w),rfl,?_,?_⟩
  · exact congrArg (moveBased (show A.level (r/2) = E.obj.stage r from
      (e _).symm.trans (congrArg E.obj.stage (Nat.mul_div_cancel' (Even.two_dvd
        (a.2.2 rfl).1))))).hom (eq w)
  · change (P.space.map (widening q hl).L : Set (V (q+l))) =
      realify (q+l) '' (LinearMap.range u.eval : Set (ℕ → ℂ))
    change (P.space : Set (V q)) = realify q '' (LinearMap.range t.eval : Set (ℕ → ℂ)) at he
    rw [hu]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,⟨v,rfl⟩,rfl⟩ := he ▸ (show y ∈ (P.space : Set (V q)) from hy)
      exact ⟨_,⟨v,rfl⟩,realify_extend t v⟩
    · rintro ⟨z,⟨v,rfl⟩,rfl⟩
      refine ⟨realify q (t.eval v),?_,(realify_extend t v).symm⟩
      rw [he]
      exact ⟨_,⟨v,rfl⟩,rfl⟩
  · symm
    change realify (q+l) (u.eval w) = Fin.append (realify q (t.eval w)) (0 : V l)
    rw [hu,realify_extend]

end Charts

structure Presentation (G : StructureGroup) where
  seq : SequentialSpectrum.{0}
  model : Model G seq
  inc : Inclusions G seq
  covers : Covers inc
  inj : ∀ r q a, Function.Injective (inc r q a).hom
  ext : ExtendsStages inc

theorem presentation (G : StructureGroup) (hg : G ≠ .framed) : Nonempty (Presentation G) := by
  obtain ⟨E,hE⟩ := models G hg
  cases G with
  | framed => exact (hg rfl).elim
  | O =>
    obtain ⟨A,R,d,red,_,_,he,_⟩ := id hE
    let e : ∀ r, E.obj.stage r = A.level r := fun r => congrArg (fun S => S.stage r) he
    exact ⟨⟨E,hE,oMaps A e,fun r _ => oCaptures A red e r,
      fun r q _ => (moveBased_inj (e r).symm).comp (((A.U r).emb q).injective.comp
        (diskEquiv A r q).injective),extends_of_chart _ (o_chart A e)⟩⟩
  | SO =>
    obtain ⟨A,R,d,red,_,_,he,_⟩ := id hE
    let e : ∀ r, E.obj.stage r = A.level r := fun r => congrArg (fun S => S.stage r) he
    exact ⟨⟨E,hE,soMaps A e,fun r _ => soCaptures A red e r,
      fun r q _ => (moveBased_inj (e r).symm).comp ((A.U r).emb q).injective,
      extends_of_chart _ (so_chart A e)⟩⟩
  | U =>
    obtain ⟨A,R,d,red,_,_,he,_⟩ := id hE
    let e : ∀ k, E.obj.stage (2*k) = A.level k := fun k => (he k).1
    refine ⟨⟨E,hE,uMaps A e,?_,fun r q _ => (moveBased_inj _).comp
      ((A.U (r/2)).emb (q/2)).injective,extends_of_chart _ (u_chart A e)⟩⟩
    intro r hr
    obtain ⟨k,hk⟩ := hr rfl
    rw [hk,← two_mul]
    exact uCaptures A red e k


section Descent
variable {K : Labels} {l : ℕ}

def SuspensionLaw (J : Inclusions G E) : Prop :=
  ∀ {n r q d l : ℕ} {X : TopCat.{0}} [CWStructure X] {K : Labels}
    (i : C(K.K,X)) (hd : d = n+r) (a : Admissible G r q)
    (b : Admissible G (r+l) (q+l)) (_ : G = .U → Even l)
    {f : Map G r q d K.K} {g : Map G (r+l) (q+l) (d+l) K.K},
    Susp f g → corrected J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ =
      corrected J (n := n) (X := X) ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩

lemma correct_eq {i : C(K.K,X)} {L : Labels} {j : C(L.K,X)}
    {a : Admissible G r q} {b : Admissible G r l} {hd : d = n+r}
    {f : Map G r q d K.K} {g : Map G r l d L.K}
    (h : stageValue J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ =
      stageValue J (n := n) (X := X) ⟨L,j,r,l,d,hd,b,g⟩) :
    corrected J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ =
      corrected J (n := n) (X := X) ⟨L,j,r,l,d,hd,b,g⟩ := by
  simp only [corrected,h]

lemma descends (ex : ExtendsStages J) (sus : SuspensionLaw J) : Compatible J := by
  intro n X _ s t h
  cases h with
  | path h => exact correct_eq J (path_value J _ _ _ h)
  | susp l _ h => exact sus _ _ _ _ l h
  | label u _ h => exact correct_eq J (label_value J _ _ _ u h)
  | @inc K i r q d l hd a b f g hl _ h =>
    apply correct_eq
    apply congrArg (value (A := spectrum E X) hd)
    apply GenLoop.ext
    intro x
    exact ContinuousMap.congr_fun (ex i a b hl h) (sphereMap d x)

def rankAt (n m : ℕ) := tailStart n + m
def dimAt (n m : ℕ) := excessDegree n + m + 2

lemma dims (n m : ℕ) : dimAt n m = n + rankAt n m := by
  have := tail_degree n m
  unfold dimAt rankAt
  omega

def Good (n m : ℕ) := 4 ∣ rankAt n m

lemma cofinal (n m : ℕ) : ∃ k, m ≤ k ∧ Good n k :=
  ⟨4*(tailStart n+m)-tailStart n,by omega,tailStart n+m,by unfold rankAt; omega⟩

lemma Good.even {n m} (h : Good n m) : Even (rankAt n m) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨2*k,by omega⟩

lemma Good.half {n m} (h : Good n m) : Even (rankAt n m / 2) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by omega⟩

abbrev Diagram (E : SequentialSpectrum.{0}) (X : TopCat.{0}) [CWStructure X] (n : ℕ) :=
  stablePiDiagram (spectrum E X) n

def finiteClass {m : ℕ} (i : C(K.K,X)) (a : Admissible G (rankAt n m) q)
    (f : Map G (rankAt n m) q (dimAt n m) K.K) : (Diagram E X n).obj m :=
  cl (E := spectrum E X) (j := n) (m := m)
    (stageLoop J (n := n) (X := X) ⟨K,i,_,q,_,dims n m,a,f⟩)

def ReadsClass (n : ℕ) (X : TopCat.{0}) [CWStructure X] (m : ℕ)
    (y : (Diagram E X n).obj m) (x : Stem G n X) : Prop :=
  ∃ (K : Labels) (i : C(K.K,X)) (q : ℕ) (a : Admissible G (rankAt n m) q)
    (f : Map G (rankAt n m) q (dimAt n m) K.K), finiteClass J i a f = y ∧
      entry (n := n) (X := X) ⟨K,i,_,q,_,dims n m,a,f⟩ = x

lemma finite_unique (P : Presentation G) (m : ℕ) (good : Good n m)
    (y : (Diagram P.seq X n).obj m) (x z : Stem G n X)
    (h : ReadsClass P.inc n X m y x) (k : ReadsClass P.inc n X m y z) : x = z := by
  obtain ⟨K,i,q,a,f,rfl,rfl⟩ := h
  obtain ⟨L,j,p,b,g,e,rfl⟩ := k
  apply fixed_rank P.inc (P.covers _ (fun _ => good.even)) P.ext P.inj (dims n m) a b i j
  exact cube_reflect (by unfold dimAt; omega) (realize_base P.inc i a f)
    (realize_base P.inc j b g) (Quotient.exact e.symm)


lemma finite_evaluate {m : ℕ} (good : Good n m) (i : C(K.K,X))
    (a : Admissible G (rankAt n m) q) (f : Map G (rankAt n m) q (dimAt n m) K.K) :
    colimit.ι (Diagram E X n) m (finiteClass J i a f) =
      corrected J (n := n) (X := X) ⟨K,i,_,q,_,dims n m,a,f⟩ := by
  simp only [corrected,good.half,ite_true]
  exact (value_tail (spectrum E X) n m _ (dims n m)).symm

lemma finite_present (sus : SuspensionLaw J) (s : Stage G n X) :
    ∃ m, Good n m ∧ ∃ y, ReadsClass J n X m y (entry s) ∧
      colimit.ι (Diagram E X n) m y = corrected J s := by
  obtain ⟨K,i,r,q,d,hd,a,f⟩ := s
  obtain ⟨m,le,good⟩ := cofinal n r
  have hr : r ≤ rankAt n m := le.trans (Nat.le_add_left _ _)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hr
  have e : G = .U → Even l := by
    intro u
    have he := good.even
    rw [hl] at he
    exact (Nat.even_add.mp he).mp (a.2.2 u).1
  have b : Admissible G (r+l) (q+l) :=
    ⟨a.1,Nat.add_le_add_right a.2.1 l,fun u =>
      ⟨(a.2.2 u).1.add (e u),(a.2.2 u).2.add (e u)⟩⟩
  obtain ⟨g,hg⟩ := PTTransitions.susp_exists (K := K) a e f
  refine ⟨m,good,?_⟩
  have aux {r d q : ℕ} (h : d = n+r) (b : Admissible G r q) (g : Map G r q d K.K)
      (er : r = rankAt n m) :
      ∃ y, ReadsClass J n X m y (entry (n := n) (X := X) ⟨K,i,r,q,d,h,b,g⟩) ∧
        colimit.ι (Diagram E X n) m y = corrected J (n := n) (X := X) ⟨K,i,r,q,d,h,b,g⟩ := by
    have ed : d = dimAt n m := h.trans ((congrArg (n+·) er).trans (dims n m).symm)
    subst r d
    exact ⟨_,⟨K,i,q,b,g,rfl,rfl⟩,finite_evaluate J good i b g⟩
  obtain ⟨y,hy,ey⟩ := aux (by omega) b g hl.symm
  have es := PTTransitions.susp_entry (K := K) i hd a b e hg
  exact ⟨y,es.symm ▸ hy,ey.trans (sus i hd a b e hg).symm⟩

def HighSuspension (J : Inclusions G E) : Prop :=
  ∀ {n m k q l : ℕ} {X : TopCat.{0}} [CWStructure X] {K : Labels}
    (i : C(K.K,X)) (hm : Good n m) (hk : Good n k) (u : m ⟶ k)
    (hr : rankAt n m + l = rankAt n k)
    (a : Admissible G (rankAt n m) q)
    (b : Admissible G (rankAt n m+l) (q+l))
    {f : Map G (rankAt n m) q (dimAt n m) K.K}
    {g : Map G (rankAt n m+l) (q+l) (dimAt n m+l) K.K},
    Susp f g →
    ReadsClass J n X k ((Diagram E X n).map u (finiteClass J i a f))
      (entry (n := n) (X := X) ⟨K,i,_,_,_,by have := dims n m; omega,b,g⟩)

lemma finite_levels (P : Presentation G) (sus : SuspensionLaw P.inc)
    (hs : HighSuspension P.inc) (n : ℕ) (X : TopCat.{0}) [CWStructure X] :
    Nonempty (FiniteLevels P.inc n X) := by
  refine ⟨⟨Good n,cofinal n,ReadsClass P.inc n X,?_,finite_unique P,
    finite_present P.inc sus,?_,?_⟩⟩
  · rintro m good ⟨a⟩
    obtain ⟨K,i,q,b,g,he⟩ := lift_cube (X := X) P.inc (P.covers _ (fun _ => good.even))
      (dims n m) (by unfold dimAt; omega) a
    refine ⟨_,K,i,q,b,g,?_,rfl⟩
    exact congrArg (cl (E := spectrum P.seq X) (j := n) (m := m)) he
  · rintro m good _ _ ⟨K,i,q,a,f,rfl,rfl⟩
    exact ⟨_,rfl,finite_evaluate P.inc good i a f⟩
  · rintro m k hm hk u _ _ ⟨K,i,q,a,f,rfl,rfl⟩
    have h : rankAt n m ≤ rankAt n k := Nat.add_le_add_left (leOfHom u) _
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h
    have e : G = .U → Even l := by
      intro _
      have he := hk.even
      rw [hl] at he
      exact (Nat.even_add.mp he).mp hm.even
    have b : Admissible G (rankAt n m+l) (q+l) :=
      ⟨a.1,Nat.add_le_add_right a.2.1 l,fun v =>
        ⟨hm.even.add (e v),(a.2.2 v).2.add (e v)⟩⟩
    obtain ⟨g,hg⟩ := PTTransitions.susp_exists (K := K) a e f
    rw [PTTransitions.susp_entry (K := K) i (dims n m) a b e hg]
    exact hs i hm hk u hl.symm a b hg

theorem comparison_of_suspension (H : ∀ G, G ≠ .framed → ∃ P : Presentation G,
    SuspensionLaw P.inc ∧ HighSuspension P.inc) : stableComparison := by
  apply assemble
  intro G hg
  obtain ⟨P,sus,hs⟩ := H G hg
  exact ⟨P.seq,P.model,P.inc,descends P.inc P.ext sus,fun n X _ =>
    bijective P.inc _ (finite_levels P sus hs n X).some⟩


def advanceBy (A : Spectrum.{0}) {r d : ℕ} (a : CubicalLoop d (A.stage r)) :
    (l : ℕ) → CubicalLoop (d+l) (A.stage (r+l))
  | 0 => a
  | l+1 => advance A _ (advanceBy A a l)

lemma value_advanceBy (A : Spectrum.{0}) (hd : d = n+r)
    (a : CubicalLoop d (A.stage r)) (l : ℕ) :
    value (A := A) (n := n) (r := r+l) (by omega) (advanceBy A a l) =
      value (A := A) hd a := by
  induction l with
  | zero => rfl
  | succ l ih =>
    exact (value_next (A := A) (n := n) (r := r+l) (by omega) (advanceBy A a l)).trans ih

lemma value_reverse {d r : ℕ} (A : Spectrum.{0}) (hd : d = n+r)
    (a : CubicalLoop d (A.stage r)) (j : Fin d) :
    value (A := A) hd (GenLoop.symmAt j a) = -value (A := A) hd a := by
  by_cases h : 2 ≤ d
  · obtain ⟨m,rfl,rfl⟩ := dimensions hd h
    rw [value_tail A n m,value_tail A n m]
    refine Eq.trans ?_ (map_neg (colimit.ι (stablePiDiagram A n) m).hom
      (cl (E := A) (j := n) (m := m) a))
    exact congrArg (colimit.ι (stablePiDiagram A n) m)
      (HomotopyGroup.inv_spec (i := j) (p := a)).symm
  rw [← value_next hd a,← value_next hd (GenLoop.symmAt j a)]
  have e : advance A r (GenLoop.symmAt j a) =
      GenLoop.symmAt j.castSucc (advance A r a) := by
    apply GenLoop.ext
    intro v
    have ev (b : CubicalLoop d (A.stage r)) (v : Box (d+1)) :
        advance A r b v = A.structureMap r (suspMk _ (v (Fin.last d)) (b (Fin.init v))) := rfl
    simp only [GenLoop.symmAt,GenLoop.coe_copy,ev]
    simp [Fin.init,Ne.symm (Fin.castSucc_ne_last j)]
    apply congrArg (fun w => A.structureMap r (suspMk _ (v (Fin.last d)) (a w)))
    funext k
    simp [Fin.init]
  rw [e]
  exact value_reverse A (congrArg Nat.succ hd) _ _
termination_by 2-d
decreasing_by omega

/-- A finite comparison, with sign implemented by a coordinate reversal.
No stable equivalence or geometric bordism is part of this condition. -/
def CubeSuspension (J : Inclusions G E) : Prop :=
  ∀ {n r q d l : ℕ} {X : TopCat.{0}} [CWStructure X] {K : Labels}
    (i : C(K.K,X)) (hd : d = n+r) (a : Admissible G r q)
    (b : Admissible G (r+l) (q+l)) (_ : G = .U → Even l)
    {f : Map G r q d K.K} {g : Map G (r+l) (q+l) (d+l) K.K},
    Susp f g →
    let x := advanceBy (spectrum E X)
      (stageLoop J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩) l
    let y := stageLoop J (n := n) (X := X) ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩
    if (Even (r/2) ↔ Even ((r+l)/2)) then GenLoop.Homotopic x y
    else ∃ j, GenLoop.Homotopic (GenLoop.symmAt j x) y

lemma suspension_of_cube (c : CubeSuspension J) : SuspensionLaw J := by
  intro n r q d l X _ K i hd a b hl f g h
  have hc := c i hd a b hl h
  let x := stageLoop J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩
  let y := stageLoop J (n := n) (X := X) ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩
  have hh : d+l = n+(r+l) := by omega
  have e := value_advanceBy (spectrum E X) hd x l
  simp only [corrected,stageValue]
  dsimp only at hc
  split at hc
  · rename_i eq
    have v := e.symm.trans (value_hom (A := spectrum E X) hh hc)
    split <;> split
    · exact v
    · tauto
    · tauto
    · exact congrArg Neg.neg v
  · rename_i ne
    obtain ⟨j,hj⟩ := hc
    have v := (value_hom (A := spectrum E X) hh hj).symm.trans
      ((value_reverse (spectrum E X) hh _ j).trans (congrArg Neg.neg e))
    rw [v]
    split <;> split
    · tauto
    · exact (neg_neg _).symm
    · rfl
    · tauto


def atDimsClass (A : Spectrum.{0}) (n m : ℕ) (hr : r = rankAt n m)
    (hd : d = dimAt n m) (x : CubicalLoop d (A.stage r)) :
    (stablePiDiagram A n).obj m := by
  subst r d
  exact cl (E := A) (j := n) (m := m) x

lemma class_step (A : Spectrum.{0}) (n m : ℕ) (hr : r = rankAt n m)
    (hd : d = dimAt n m) (x : CubicalLoop d (A.stage r)) :
    (stablePiDiagram A n).map (homOfLE (Nat.le_succ m)) (atDimsClass A n m hr hd x) =
    atDimsClass A n (m+1) (r := r+1) (d := d+1) (congrArg Nat.succ hr)
      (congrArg Nat.succ hd) (advance A r x) := by
  subst r d
  exact clNext (E := A) (j := n) (m := m) x

lemma reads_of_hom {m : ℕ} (i : C(K.K,X)) (b : Admissible G r q) (g : Map G r q d K.K)
    (hr : r = rankAt n m) (hd : d = dimAt n m)
    (x : CubicalLoop d ((spectrum E X).stage r))
    (h : GenLoop.Homotopic x (stageLoop J (n := n) (X := X)
      ⟨K,i,r,q,d,hd.trans ((dims n m).trans (congrArg (n+·) hr.symm)),b,g⟩)) :
    ReadsClass J n X m (atDimsClass (spectrum E X) n m hr hd x)
      (entry (n := n) (X := X) ⟨K,i,r,q,d,
        hd.trans ((dims n m).trans (congrArg (n+·) hr.symm)),b,g⟩) := by
  subst r d
  exact ⟨K,i,q,b,g,Quotient.sound h.symm,rfl⟩

lemma cl_advanceBy (A : Spectrum.{0}) (n m l : ℕ) (x : LoopAt A n m) :
    (stablePiDiagram A n).map (homOfLE (Nat.le_add_right m l))
      (cl (E := A) (j := n) (m := m) x) =
    atDimsClass A n (m+l) (r := rankAt n m+l) (d := dimAt n m+l)
      (by unfold rankAt; omega) (by unfold dimAt; omega) (advanceBy A x l) := by
  induction l with
  | zero =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right m 0)) (𝟙 m),
      CategoryTheory.Functor.map_id]
    rfl
  | succ l ih =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right m (l+1)))
      (homOfLE (Nat.le_add_right m l) ≫ homOfLE (Nat.le_succ _)),
      Functor.map_comp,ConcreteCategory.comp_apply,ih]
    exact class_step A n (m+l) _ _ _

lemma high_of_cube (c : CubeSuspension J) : HighSuspension J := by
  intro n m k q l X _ K i hm hk u hr a b f g hg
  have e : G = .U → Even l := by
    intro _
    have he := hk.even
    rw [← hr] at he
    exact (Nat.even_add.mp he).mp hm.even
  have hc := c i (dims n m) a b e hg
  have par : Even (rankAt n m/2) ↔ Even ((rankAt n m+l)/2) := by
    rw [hr]
    exact iff_of_true hm.half hk.half
  dsimp only at hc
  rw [ite_eq_left par] at hc
  have eq : k = m+l := by unfold rankAt at hr; omega
  subst k
  rw [Subsingleton.elim u (homOfLE (Nat.le_add_right m l))]
  unfold finiteClass
  erw [cl_advanceBy (spectrum E X) n m l]
  exact reads_of_hom J i b g hr (by unfold dimAt; omega) _ hc

theorem comparison_of_cube (H : ∀ G, G ≠ .framed → ∃ P : Presentation G,
    CubeSuspension P.inc) : stableComparison := by
  apply comparison_of_suspension
  intro G hg
  obtain ⟨P,hp⟩ := H G hg
  exact ⟨P,suspension_of_cube P.inc hp,high_of_cube P.inc hp⟩


open StructuredZeroCore NormalTransport.Stages

lemma append_empty {D : Type} {m : ℕ} (x : Fin m → D) (y : Fin 0 → D) :
    Fin.append x y = x := Fin.append_right_nil _ _ rfl

lemma order_empty {m : ℕ} (a : Datum G r m q) (h : CanAdd G 0) :
    OrderedSum a (coords h) a rfl rfl := by
  refine ⟨rfl,fun v w => ⟨v,?_,?_⟩,?_⟩
  · rw [append_empty]; rfl
  · rw [append_empty]; rfl
  intro u v
  refine ⟨u,?_,rfl,?_⟩
  · have e : orient (coords h) v = 1 := by
      by_cases hs : G = .SO
      · have m : (fun i j : Fin 0 => (v j).val i) = (1 : Matrix (Fin 0) (Fin 0) ℝ) := by
          funext i
          exact Fin.elim0 i
        rw [(coords_std h).2.2 hs,m,Matrix.det_one,ite_eq_left zero_lt_one]
      · exact Grass.unsigned _ hs _
    rw [e,mul_one]
  · intro k
    rw [append_empty]
    exact (append_empty _ _).symm

lemma susp_empty {K : Labels} (a : Admissible G r q)
    {f : Map G r q d K.K} {g : Map G (r+0) (q+0) (d+0) K.K}
    (h : Susp (l := 0) f g) : f = g := by
  have eq : f.f = g.f := by
    ext x
    cases x with
    | none => exact f.based.trans g.based.symm
    | some x =>
      have hx := h x 0
      rw [append_empty] at hx
      by_cases e : f.f ↑x = (Target G r q K.K).point
      · exact e.trans (hx.1 e).symm
      obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
      have can : CanAdd G 0 := fun _ => Even.zero
      have hg := hx.2.2 _ (selfDatum P) _ _ (coords_std can) (order_empty _ can) _ _ hv
      rw [append_empty] at hg
      exact Result44.same_reads hv hg
  cases f
  cases g
  congr


/-- To compare a positive suspension it suffices to exhibit a single map
in the prescribed suspension coordinates, since these determine it uniquely. -/
lemma susp_unique {K : Labels} (a : Admissible G r q) (hl : CanAdd G l)
    {f : Map G r q d K.K} {g g' : Map G (r+l) (q+l) (d+l) K.K}
    (h : Susp f g) (h' : Susp f g') : g = g' := by
  have eq : g.f = g'.f := by
    ext z
    cases z with
    | none => exact g.based.trans g'.based.symm
    | some z =>
      obtain ⟨⟨x,y⟩,rfl⟩ := (FramedCollapse.join d l).surjective z
      by_cases e : f.f ↑x = (Target G r q K.K).point
      · exact ((h x y).1 e).trans ((h' x y).1 e).symm
      obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
      exact Result44.same_reads (susp_read hl h x y hv) (susp_read hl h' x y hv)
  cases g
  cases g'
  congr

def PositiveComparison (J : Inclusions G E) : Prop :=
  ∀ {n r q d l : ℕ} {X : TopCat.{0}} [CWStructure X] {K : Labels}
    (i : C(K.K,X)) (hd : d = n+r) (a : Admissible G r q)
    (b : Admissible G (r+l) (q+l)) (_ : G = .U → Even l) (_ : 0 < l)
    (f : Map G r q d K.K), ∃ g : Map G (r+l) (q+l) (d+l) K.K, Susp f g ∧
    let x := advanceBy (spectrum E X)
      (stageLoop J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩) l
    let y := stageLoop J (n := n) (X := X) ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩
    if (Even (r/2) ↔ Even ((r+l)/2)) then GenLoop.Homotopic x y
    else ∃ j, GenLoop.Homotopic (GenLoop.symmAt j x) y

lemma cube_of_positive (h : PositiveComparison J) : CubeSuspension J := by
  intro n r q d l X _ K i hd a b hl f g hg
  cases l with
  | zero =>
    obtain rfl := susp_empty a hg
    dsimp only
    split
    · exact GenLoop.Homotopic.refl _
    · rename_i hn
      exact (hn Iff.rfl).elim
  | succ l =>
    obtain ⟨g',hg',e⟩ := h i hd a b hl (Nat.succ_pos _) f
    obtain rfl := susp_unique a hl hg hg'
    exact e

end Descent

open ThomRingSpec

def RealShifts {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Frame ℝ r N × JointTopology.Bundles.Frames.Std ℝ r → T r N}
    (A : Tower ℝ T ev)
    (maps : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1))) : Prop :=
  ∃ R : ThomRingSpec.Ring A, A.blocks ∧ ThomRingSpec.comparison R ∧
    ∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x, maps r (suspMk _ t x) = shift R r (chart t) x

def ComplexShifts (A : Utower)
    (maps : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))) : Prop :=
  ∃ R : ThomRingSpec.Ring A, A.blocks ∧ ThomRingSpec.comparison R ∧
    ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      maps r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t,chart u⟩ x

theorem comparison_of_shifts
    (ho : ∀ (A : Otower) d, RealShifts A d →
      PositiveComparison (oMaps (E := ⟨⟨A.level,d⟩,A.cg⟩) A (fun _ => rfl)))
    (hs : ∀ (A : SOtower) d, RealShifts A d →
      PositiveComparison (soMaps (E := ⟨⟨A.level,d⟩,A.cg⟩) A (fun _ => rfl)))
    (hu : ∀ (A : Utower) d, ComplexShifts A d →
      ∀ (E : SequentialSpectrum.{0}) (h : interleaves A.level d E),
        PositiveComparison (uMaps (E := E) A (fun k => (h k).1))) :
    Result44Spec.stableComparison := by
  apply comparison_of_cube
  intro G hg
  obtain ⟨E,hE⟩ := models G hg
  cases G with
  | framed => exact (hg rfl).elim
  | O =>
    obtain ⟨A,R,d,red,blocks,cmp,he,step⟩ := hE
    let B : SequentialSpectrum.{0} := ⟨⟨A.level,d⟩,A.cg⟩
    let e : ∀ r, B.obj.stage r = A.level r := fun _ => rfl
    exact ⟨⟨B,⟨A,R,d,red,blocks,cmp,rfl,step⟩,oMaps A e,fun r _ => oCaptures A red e r,
      fun r q _ => (moveBased_inj (e r).symm).comp (((A.U r).emb q).injective.comp
        (diskEquiv A r q).injective),extends_of_chart _ (o_chart A e)⟩,
      cube_of_positive _ (ho A d ⟨R,blocks,cmp,step⟩)⟩
  | SO =>
    obtain ⟨A,R,d,red,blocks,cmp,he,step⟩ := hE
    let B : SequentialSpectrum.{0} := ⟨⟨A.level,d⟩,A.cg⟩
    let e : ∀ r, B.obj.stage r = A.level r := fun _ => rfl
    exact ⟨⟨B,⟨A,R,d,red,blocks,cmp,rfl,step⟩,soMaps A e,fun r _ => soCaptures A red e r,
      fun r q _ => (moveBased_inj (e r).symm).comp ((A.U r).emb q).injective,
      extends_of_chart _ (so_chart A e)⟩,cube_of_positive _ (hs A d ⟨R,blocks,cmp,step⟩)⟩
  | U =>
    obtain ⟨A,R,d,red,blocks,cmp,he,step⟩ := id hE
    let e : ∀ k, E.obj.stage (2*k) = A.level k := fun k => (he k).1
    refine ⟨⟨E,hE,uMaps A e,?_,fun r q _ => (moveBased_inj _).comp
      ((A.U (r/2)).emb (q/2)).injective,extends_of_chart _ (u_chart A e)⟩,
      cube_of_positive _ (hu A d ⟨R,blocks,cmp,step⟩ E he)⟩
    intro r hr
    obtain ⟨k,hk⟩ := hr rfl
    rw [hk,← two_mul]
    exact uCaptures A red e k


section Successive
open StructuredZeroCore NormalTransport.Stages
variable {K : Labels} {k l : ℕ}

lemma same_plane {m s p : ℕ} {a : Datum G r d q} {b c : Datum G s m p}
    (ab : Records a b) (ac : Records a c) : b.plane = c.plane := by
  let u := (Module.finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
  obtain ⟨v,hv,ev⟩ := ab u
  obtain ⟨w,hw,ew⟩ := ac u
  exact PTTransitions.plane_ext (v.map b.iso) (w.map c.iso)
    (fun i => atN_ext fun j => (ev i j).2.trans (ew i j).2.symm) (hv.trans hw.symm)

lemma iterated_reads (hk : CanAdd G k) (hl : CanAdd G l)
    {f : Map G r q d K.K} {g : Map G (r+k) (q+k) (d+k) K.K}
    {h : Map G (r+k+l) (q+k+l) (d+k+l) K.K}
    (fg : Susp f g) (gh : Susp g h) (x : V d) (y : V k) (z : V l)
    {P v t} (hr : Reads (f.f ↑x) P v t) :
    let a := grow (selfDatum P) hk
    Reads (h.f ↑(Fin.append (Fin.append x y) z)) (grow a hl).plane
      (Fin.append (Fin.append v y) z) t :=
  (gh (Fin.append x y) z).2.2 _ (grow (selfDatum P) hk) _ _ (coords_std hl)
    (grow_order _ hl) _ _ (susp_read hk fg x y hr)

lemma iterated_records (hk : CanAdd G k) (hl : CanAdd G l) (P : Grass G r q) :
    Records (selfDatum P) (grow (grow (selfDatum P) hk) hl) :=
  (records_sum (coords_std hk) (grow_order _ hk)).trans
    (records_sum (coords_std hl) (grow_order _ hl)) (Nat.le_add_right _ _) (by omega) (by omega)

lemma susp_composite (a : Admissible G r q) (hk : CanAdd G k) (hl : CanAdd G l)
    {f : Map G r q d K.K} {g : Map G (r+k) (q+k) (d+k) K.K}
    {h : Map G (r+k+l) (q+k+l) (d+k+l) K.K}
    {p : Map G (r+(k+l)) (q+(k+l)) (d+(k+l)) K.K}
    (fg : Susp f g) (gh : Susp g h) (fp : Susp f p) (small : l = 1 ∨ l = 2) :
    HEq h p := by
  have hkl : CanAdd G (k+l) := fun e => (hk e).add (hl e)
  rcases small with rfl|rfl <;>
    apply heq_of_eq <;> suffices h.f = p.f by cases h; cases p; congr
  all_goals
    ext u
    cases u with
    | none => exact h.based.trans p.based.symm
    | some u =>
      obtain ⟨⟨v,z⟩,rfl⟩ := (FramedCollapse.join _ _).surjective u
      obtain ⟨⟨x,y⟩,rfl⟩ := (FramedCollapse.join d k).surjective v
      change h.f ↑(Fin.append (Fin.append x y) z) = p.f ↑(Fin.append (Fin.append x y) z)
      have app : Fin.append (Fin.append x y) z = Fin.append x (Fin.append y z) :=
        Fin.append_assoc x y z
      by_cases e : f.f ↑x = (Target G r q K.K).point
      · exact ((gh _ z).1 ((fg x y).1 e)).trans
          ((congrArg (fun w => p.f (OnePoint.some w)) app).trans
            ((fp x (Fin.append y z)).1 e)).symm
      obtain ⟨P,w,t,hw⟩ := reads_exists a _ e
      have hh := iterated_reads (K := K) hk hl fg gh x y z hw
      have hp := susp_read hkl fp x (Fin.append y z) hw
      have planes := same_plane (iterated_records hk hl P)
        (records_sum (coords_std hkl) (grow_order _ hkl))
      change Reads (h.f ↑(Fin.append (Fin.append x y) z)) (grow (grow (selfDatum P) hk) hl).plane (Fin.append (Fin.append w y) z) t at hh
      rw [planes,show Fin.append (Fin.append w y) z = Fin.append w (Fin.append y z) from
        Fin.append_assoc w y z] at hh
      exact (Result44.same_reads hh hp).trans
        (congrArg (fun w => p.f (OnePoint.some w)) app).symm


def Signed (s t : ℕ) (a b : CubicalLoop d W) : Prop :=
  if (Even (s/2) ↔ Even (t/2)) then GenLoop.Homotopic a b
  else ∃ j, GenLoop.Homotopic (GenLoop.symmAt j a) b

lemma Signed.trans {s t u : ℕ} {a b c : CubicalLoop d W}
    (ab : Signed s t a b) (bc : Signed t u b c) : Signed s u a c := by
  unfold Signed at *
  split at ab
  · split at bc
    · rw [ite_eq_left (by tauto)]
      exact ab.trans bc
    · rw [ite_eq_right (by tauto)]
      obtain ⟨j,h⟩ := bc
      letI : Nonempty (Fin d) := ⟨j⟩
      refine ⟨j,GenLoop.Homotopic.trans ?_ h⟩
      have e : (⟦a⟧ : HomotopyGroup (Fin d) W.space W.point) = ⟦b⟧ := Quotient.sound ab
      exact Quotient.exact ((HomotopyGroup.inv_spec (i := j) (p := a)).symm.trans
        ((congrArg (fun x : HomotopyGroup (Fin d) W.space W.point => x⁻¹) e).trans
          (HomotopyGroup.inv_spec (i := j) (p := b))))
  · obtain ⟨j,h⟩ := ab
    split at bc
    · rw [ite_eq_right (by tauto)]
      exact ⟨j,h.trans bc⟩
    · rw [ite_eq_left (by tauto)]
      obtain ⟨i,k⟩ := bc
      letI : Nonempty (Fin d) := ⟨j⟩
      have e := (HomotopyGroup.inv_spec (i := j) (p := a)).trans (Quotient.sound h)
      have e' := (HomotopyGroup.inv_spec (i := i) (p := b)).trans (Quotient.sound k)
      rw [← e] at e'
      exact Quotient.exact ((@inv_inv (HomotopyGroup (Fin d) W.space W.point) _ ⟦a⟧).symm.trans e')

lemma Signed.next {s t : ℕ} {A : Spectrum.{0}} {a b : CubicalLoop d (A.stage r)}
    (h : Signed s t a b) : Signed s t (advance A r a) (advance A r b) := by
  unfold Signed at *
  split at h
  · rename_i he
    rw [ite_eq_left he]
    exact mapLoop_homotopic _ (suspendLoop_homotopic h)
  · rename_i he
    rw [ite_eq_right he]
    obtain ⟨j,hj⟩ := h
    have H := mapLoop_homotopic (A.structureMap r) (suspendLoop_homotopic hj)
    have e : advance A r (GenLoop.symmAt j a) =
        GenLoop.symmAt j.castSucc (advance A r a) := by
      apply GenLoop.ext
      intro v
      have ev (b : CubicalLoop d (A.stage r)) (v : Box (d+1)) :
          advance A r b v = A.structureMap r (suspMk _ (v (Fin.last d)) (b (Fin.init v))) := rfl
      simp only [GenLoop.symmAt,GenLoop.coe_copy,ev]
      simp [Fin.init,Ne.symm (Fin.castSucc_ne_last j)]
      apply congrArg (fun w => A.structureMap r (suspMk _ (v (Fin.last d)) (a w)))
      funext k
      simp [Fin.init]
    exact ⟨j.castSucc,e ▸ (show GenLoop.Homotopic (advance A r (GenLoop.symmAt j a))
      (advance A r b) from H)⟩

def LineComparison (J : Inclusions G E) (l : ℕ) : Prop :=
  ∀ {n r q d : ℕ} {X : TopCat.{0}} [CWStructure X] {K : Labels}
    (i : C(K.K,X)) (hd : d = n+r) (a : Admissible G r q)
    (b : Admissible G (r+l) (q+l)) {f : Map G r q d K.K}
    {g : Map G (r+l) (q+l) (d+l) K.K}, Susp f g →
    Signed r (r+l)
      (advanceBy (spectrum E X) (stageLoop J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩) l)
      (stageLoop J (n := n) (X := X) ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩)

lemma line_add (small : l = 1 ∨ l = 2) (hk : CanAdd G k) (hl : CanAdd G l)
    (u : LineComparison J k) (v : LineComparison J l) : LineComparison J (k+l) := by
  intro n r q d X _ K i hd a b f p fp
  have c : Admissible G (r+k) (q+k) :=
    ⟨a.1,Nat.add_le_add_right a.2.1 k,fun e =>
      ⟨(a.2.2 e).1.add (hk e),(a.2.2 e).2.add (hk e)⟩⟩
  obtain ⟨g,fg⟩ := PTTransitions.susp_exists (K := K) a hk f
  obtain ⟨h,gh⟩ := PTTransitions.susp_exists (K := K) c hl g
  have e := susp_composite (K := K) a hk hl fg gh fp small
  have h₁ := u i hd a c fg
  rcases small with rfl|rfl
  · obtain rfl := eq_of_heq e
    exact (Signed.next (A := spectrum E X) (r := r+k) h₁).trans (v i (n := n) (by omega) c b gh)
  · obtain rfl := eq_of_heq e
    exact (Signed.next (A := spectrum E X) (r := r+k+1)
      (Signed.next (A := spectrum E X) (r := r+k) h₁)).trans (v i (n := n) (by omega) c b gh)

lemma line_zero : LineComparison J 0 := by
  intro n r q d X _ K i hd a b f g h
  obtain rfl := susp_empty a h
  unfold Signed
  split
  · exact GenLoop.Homotopic.refl _
  · rename_i hn
    exact (hn Iff.rfl).elim

lemma positive_real (hg : G ≠ .U) (line : LineComparison J 1) : PositiveComparison J := by
  intro n r q d l X _ K i hd a b hl _ f
  have all : ∀ k, LineComparison J k := by
    intro k
    induction k with
    | zero => exact line_zero J
    | succ k ih =>
      exact line_add J (.inl rfl) (fun e => (hg e).elim)
        (fun e => (hg e).elim) ih line
  obtain ⟨g,h⟩ := PTTransitions.susp_exists (K := K) a hl f
  exact ⟨g,h,all l i hd a b h⟩

lemma positive_complex (J : Inclusions .U E) (line : LineComparison J 2) :
    PositiveComparison J := by
  intro n r q d l X _ K i hd a b hl _ f
  have all : ∀ k, LineComparison J (2*k) := by
    intro k
    induction k with
    | zero => exact line_zero J
    | succ k ih =>
      rw [Nat.mul_succ]
      exact line_add J (.inr rfl) (fun _ => even_two_mul _) (fun _ => even_two) ih line
  obtain ⟨k,hk⟩ := hl rfl
  rw [← two_mul] at hk
  subst l
  obtain ⟨g,h⟩ := PTTransitions.susp_exists (K := K) a hl f
  exact ⟨g,h,all k i hd a b h⟩
end Successive

section Rotation
open JointTopology.Bundles JointTopology.Bundles.Frames StructuredZeroCore
variable {F : Type} [RCLike F]

def cycleLine (r : ℕ) (c : F) : Std F (r+1) →ₗ[F] Std F (r+1) where
  toFun x := Fin.append (fun j : Fin r => x j.succ) (fun _ : Fin 1 => c * x 0)
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [mul_add]
  map_smul' a x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [mul_left_comm]

lemma cycle_pair {c : F} (hc : star c * c = 1) (x y : Std F (r+1)) :
    pairing (cycleLine r c x) (cycleLine r c y) = pairing x y := by
  rw [show cycleLine r c x = appendEquiv ((fun j : Fin r => x j.succ),
    (fun _ : Fin 1 => c * x 0)) from rfl,
    show cycleLine r c y = appendEquiv ((fun j : Fin r => y j.succ),
    (fun _ : Fin 1 => c * y 0)) from rfl,pairing_append]
  unfold pairing
  rw [Fin.sum_univ_succ (n := r)]
  simp only [Fin.sum_univ_one,star_mul]
  rw [add_comm]
  congr 1
  calc
    _ = (star c * c) * (star (x 0) * y 0) := by ring
    _ = _ := by rw [hc,one_mul]

open JointTopology.Bundles.Grass
def cycleIso (r : ℕ) {c : F} (hc : star c * c = 1) : isometryGroup F (r+1) :=
  ⟨LinearEquiv.ofInjectiveEndo (cycleLine r c) (by
    intro x y h
    funext i
    rw [← Charts.pairing_single x i,← Charts.pairing_single y i,← cycle_pair hc _ x,← cycle_pair hc _ y,h]),
    cycle_pair hc⟩

lemma cycle_det (r : ℕ) {c : F} (hc : star c * c = 1) :
    ↑(LinearEquiv.det (cycleIso r hc).val) = ((-1 : F)^r * c) := by
  rw [LinearEquiv.coe_det]
  change LinearMap.det (cycleLine r c) = _
  rw [← LinearMap.det_toMatrix',Matrix.det_succ_column_zero,Fin.sum_univ_castSucc]
  have h (i : Fin r) (j : Fin (r+1)) :
      LinearMap.toMatrix' (cycleLine r c) i.castSucc j = (Pi.single j (1 : F) : Std F (r+1)) i.succ := by
    rw [LinearMap.toMatrix'_apply]
    change Fin.append (fun k : Fin r => (Pi.single j (1 : F) : Std F (r+1)) k.succ) (fun _ : Fin 1 => c * (Pi.single j (1 : F) : Std F (r+1)) 0) (Fin.castAdd 1 i) = _
    rw [Fin.append_left]
  have b : LinearMap.toMatrix' (cycleLine r c) (Fin.last r) 0 = c := by
    rw [LinearMap.toMatrix'_apply]
    change Fin.append (fun j : Fin r => (Pi.single (0 : Fin (r+1)) (1 : F) : Std F (r+1)) j.succ)
      (fun _ : Fin 1 => c * (Pi.single (0 : Fin (r+1)) (1 : F) : Std F (r+1)) 0) (Fin.natAdd r 0) = _
    simp
  have e : (LinearMap.toMatrix' (cycleLine r c)).submatrix Fin.castSucc Fin.succ = 1 := by
    ext i j
    simp [Matrix.submatrix_apply,h,Pi.single_apply,Matrix.one_apply]
  simp [h,b,e]


open JointTopology.Bundles.Grass
def cyclePlacement (N : ℕ) {c : F} (hc : star c * c = 1) : Frame F (1+N) (N+1) :=
  frameOfLinear ((cycleLine N c).comp
    (ThomRing.relabel (finCongr (Nat.add_comm 1 N))).toLinearMap) (fun x y =>
      (cycle_pair hc _ _).trans (ThomRing.pair_relabel _ x y))

lemma cycle_cons (c z : F) (v : Std F r) :
    cycleLine r c (Fin.cons z v) = Fin.append v (fun _ : Fin 1 => c*z) := by
  change Fin.append (fun j : Fin r => (Fin.cons z v : Std F (r+1)) j.succ)
    (fun _ : Fin 1 => c * (Fin.cons z v : Std F (r+1)) 0) = _
  simp

lemma cycle_frame {c : F} (hc : star c * c = 1)
    (a : Frame F r q) (e : Frame F 1 1) (he : ∀ v (j : Fin 1), e.eval v j.val = v j)
    (b : Frame F (r+1) (q+1))
    (hb : ∀ w, b.eval w = (actBlock (cyclePlacement q hc) e a).eval
      (w ∘ finCongr (Nat.add_comm 1 r))) :
    b = Grass.right (moreFrame a 1) (cycleIso r hc) := by
  apply Charts.columns_injective
  suffices h : ∀ w, b.eval w = (moreFrame a 1).eval (cycleLine r c w) from
    funext fun i => h _
  intro w
  let v : Std F r := fun i => w i.succ
  have hw : w = Fin.cons (w 0) v := by
    funext i
    cases i using Fin.cases <;> simp [v]
  have ht : w ∘ finCongr (Nat.add_comm 1 r) = Fin.append (fun _ : Fin 1 => w 0) v := by
    conv => lhs; rw [hw,← ThomRing.cons_append]
    funext i
    simp
  rw [hb,ht,actBlock_eval,show (fun j : Fin 1 => e.eval (fun _ => w 0) j.val) =
    (fun _ => w 0) from funext (he _)]
  conv => rhs; rw [hw,cycle_cons]
  funext j
  by_cases hj : j < q+1
  · let i : Fin (q+1) := ⟨j,hj⟩
    refine Eq.trans ?_ (more_eval a v (fun _ : Fin 1 => c*w 0) i).symm
    refine (Models.zeroPad_fin (cycleLine q c
      (Fin.append (fun _ : Fin 1 => w 0) (fun k : Fin q => a.eval v k.val) ∘
        (finCongr (Nat.add_comm 1 q)).symm)) i).trans ?_
    rw [ThomRing.cons_append,cycle_cons]
  · rw [ThomRing.outside _ _ (by omega),ThomRing.outside _ _ (by omega)]


variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Raw F r N → T r N} {A : Tower F T ev}

def ShiftHomotopy (R : ThomRingSpec.Ring A) (r N : ℕ) (c : F) : Prop :=
  let D := smash (compactify F) (compactify (T r N))
  ∃ f g : BasedMap D (A.level (r+1)), f.hom.HomotopicRel g.hom {D.point} ∧
    ∀ (a : Frame F r N) v z,
      let x := pairClass (X := compactify F) (Y := compactify (T r N))
        (OnePoint.some z) (OnePoint.some (ev r N (a,v)))
      f x = shift R r z (A.rep a v) ∧
      g x = A.rep (moreFrame a 1) (Fin.append v (fun _ : Fin 1 => c*z))

lemma shift_homotopy (R : ThomRingSpec.Ring A) (r N : ℕ) {c : F} (hc : star c * c = 1)
    (hp : ∀ r N, IsProperMap (ev r N)) (hs : ∀ r N, Function.Surjective (ev r N))
    (he : RespectsBlocks T ev)
    (hr : ∀ (a : Frame F (r+1) (N+1)) v,
      ev _ _ (Grass.right a (cycleIso r hc),v) = ev _ _ (a,cycleLine r c v)) :
    ShiftHomotopy R r N c := by
  let : ∀ r N, T2Space (OnePoint (T r N)) := A.haus
  let : ∀ r N, T2Space (T r N) := fun _ _ => OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : ∀ r N, LocallyCompactSpace (T r N) := fun _ _ =>
    OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : T2Space (Frame F 1 1) := frameHausdorff
  obtain ⟨a,ha,η⟩ := R.standard 1
  let u := (Homeomorph.piUnique (fun _ : Fin 1 => F)).symm
  have pu : IsProperMap (fun z : F => (a,u z)) := (prepend_proper a).comp u.isProperMap
  obtain ⟨p,pp⟩ := ThomRing.fixedSmash (Z := T r N) _ ((hp 1 1).comp pu)
  let D := smash (compactify (T 1 1)) (compactify (T r N))
  obtain ⟨e,hb,hd⟩ := A.exteriorFormula 1 r 1 N
  choose g pg hg using finiteBlockMap hp hs he 1 r 1 N
  let B (L) (b : Frame F (1+N) L) (x : D) :=
    (A.U (1+r)).inc L (OnePoint.map (fun y => g L (b,y)) (e x))
  have cont (L) : Continuous (fun z : Frame F (1+N) L × D => B L z.1 z.2) := by
    let : CompactSpace (Frame F (1+N) L) := frameCompact
    let : T2Space (Frame F (1+N) L) := frameHausdorff
    exact ((A.U (1+r)).emb L).continuous.comp ((properFamily _ (pg L)).comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  let P (L) (b : Frame F (1+N) L) : BasedMap D (A.level (1+r)) :=
    ⟨⟨B L b,(cont L).comp (continuous_const.prodMk continuous_id)⟩, by
      change B L b D.point = A.pt _
      unfold B
      rw [show e D.point = ∞ from hb,OnePoint.map_infty,A.basedInc]⟩
  have compat (L) (b : Frame F (1+N) L) :
      P (L+1) (extend (by simp) b) = P L b := by
    apply BasedMap.ext
    intro x
    change B (L+1) _ x = B L b x
    unfold B
    generalize e x = y
    induction y using OnePoint.rec with
    | infty => rw [OnePoint.map_infty,OnePoint.map_infty,A.basedInc,A.basedInc]
    | coe y =>
      obtain ⟨⟨a₀,v⟩,hx⟩ := hs 1 1 y.1
      obtain ⟨⟨a₁,w⟩,hy⟩ := hs r N y.2
      rw [← Prod.eta y,← hx,← hy,OnePoint.map_some,OnePoint.map_some,hg,hg,
        ← (A.U (1+r)).compat L,A.step]
      rfl
  obtain ⟨L,i,hi⟩ := R.product 1 r 1 N
  let k := R.act (finCongr (Nat.add_comm 1 r))
  have H := placementHomotopy P cont compat (coordinateFrame i) (cyclePlacement N hc)
  refine ⟨k.comp ((P L (coordinateFrame i)).comp p),
    k.comp ((P (N+1) (cyclePlacement N hc)).comp p),
    (ThomRing.pre (f := P L (coordinateFrame i))
      (g := P (N+1) (cyclePlacement N hc)) H p).comp_continuousMap k.hom,?_⟩
  intro b v z x
  have evalP (m) (t : Frame F (1+N) m) :
      P m t (p x) = A.rep (actBlock t a b) (Fin.append (fun _ => z) v) := by
    change B m t (p x) = _
    have hx : p x = pairClass (X := compactify (T 1 1)) (Y := compactify (T r N))
        (OnePoint.some (ev 1 1 (a,fun _ => z))) (OnePoint.some (ev r N (b,v))) :=
      pp z (ev r N (b,v))
    unfold B
    rw [hx,hd,OnePoint.map_some,hg]
    rfl
  constructor
  · obtain ⟨b',hb',eb'⟩ := hi a b
    have eq : blockFrame i a b = b' := by
      apply Charts.columns_injective
      suffices h : ∀ w, (blockFrame i a b).eval w = b'.eval w from funext fun j => h _
      intro w
      obtain ⟨⟨s,t⟩,rfl⟩ := (appendEquiv (r := 1) (s := r)).surjective w
      funext j
      by_cases hj : j < L
      · exact (blockFrame_spec i a b s t ⟨j,hj⟩).trans (hb' s t ⟨j,hj⟩).symm
      · rw [ThomRing.outside _ _ (by omega),ThomRing.outside _ _ (by omega)]
    change k (P L (coordinateFrame i) (p x)) =
      k (R.mul 1 r (R.η 1 (OnePoint.some (fun _ => z))) (A.rep b v))
    rw [evalP,actBlock_coord,eq,η,eb']
  · obtain ⟨b',hb',eb'⟩ := ThomRing.act_frame R (Nat.add_comm 1 r)
      (actBlock (cyclePlacement N hc) a b)
    change R.act _ (P (N+1) (cyclePlacement N hc) (p x)) = _
    rw [evalP,eb',ThomRing.cons_append,cycle_frame hc b a ha b' hb']
    unfold Tower.rep
    rw [hr,cycle_cons]


lemma standard_shift {A : Tower F (fun r n => Grass.Tautological F r ↑n)
    (fun _ _ => evaluate)} (R : ThomRingSpec.Ring A) (r N : ℕ) {c : F}
    (hc : star c * c = 1) : ShiftHomotopy R r N c := by
  apply shift_homotopy R r N hc
    (fun n m => properEvaluation (Models.standard F n m) (A.haus n m))
    (fun n m => evaluationSurj (Models.standard F n m) Charts.span_surjective)
  · intro i j l m k t a a' b b' v v' w w' p q
    apply (Models.standard F (i+j) k).ext
    · exact actBlock_span t (congrArg Grass.Tautological.base p)
        (congrArg Grass.Tautological.base q)
    · have e : a.eval v = a'.eval v' := congrArg (fun y => y.vector.val) p
      have f : b.eval w = b'.eval w' := congrArg (fun y => y.vector.val) q
      change (actBlock t a b).eval (Fin.append v w) = (actBlock t a' b').eval (Fin.append v' w')
      rw [actBlock_eval,actBlock_eval,e,f]
  · intro a v
    apply (Models.standard F (r+1) (N+1)).ext
    · exact Charts.span_right _ _
    · rfl

lemma real_unit (r : ℕ) : star ((-1 : ℝ)^r) * (-1)^r = 1 := by
  rw [star_trivial,← mul_pow]
  simp

theorem o_shift {A : Otower} (R : ThomRingSpec.Ring A) (r N : ℕ) :
    ShiftHomotopy R r N ((-1)^r) := standard_shift R r N (real_unit r)

theorem u_shift {A : Utower} (R : ThomRingSpec.Ring A) (r N : ℕ) :
    ShiftHomotopy R r N Complex.I := standard_shift R r N (by simp [Complex.star_def])

theorem so_shift {A : SOtower} (R : ThomRingSpec.Ring A) (r N : ℕ) :
    ShiftHomotopy R r N ((-1)^r) := by
  apply shift_homotopy R r N (real_unit r)
    (fun n m => properEvaluation (Models.oriented n m) (A.haus n m))
    (fun n m => evaluationSurj (Models.oriented n m) Charts.oriented_surjective)
    oriented_respectsBlocks
  intro a v
  apply (Models.oriented (r+1) (N+1)).ext
  · symm
    have h : LinearEquiv.det (cycleIso r (real_unit r)).val = 1 := by
      apply Units.ext
      rw [cycle_det,← mul_pow]
      simp
    exact Quotient.sound ⟨⟨cycleIso r (real_unit r),h⟩,rfl⟩
  · rfl

end Rotation

section LabeledFamily
open private smashQ smashBase intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open StructuredZeroCore
variable {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
  {B C U Z : BasedSpace.{0}}

lemma smash_continuous [CompactSpace B] [CompactSpace U] [T2Space B] [T2Space U]
    (f : D → BasedMap B C) (g : BasedMap U Z)
    (hf : Continuous (fun p : D × B => f p.1 p.2)) :
    Continuous (fun p : D × smash B U => ThomLabels.smashMap (f p.1) g p.2) := by
  let : T2Space (smash B U) := (smashFacts B U).2
  have h : IsQuotientMap (fun p : B × U => smashPoint B U p.1 p.2) :=
    ((smashFacts B U).1.isClosedMap).isQuotientMap (smashFacts B U).1 (fun x => Quot.exists_rep x)
  apply h.continuous_lift_prod_right
  refine (smashQ C Z).continuous.comp (f := fun p : D × B × U =>
    (show Spaces.product C Z from (f p.1 p.2.1,g p.2.2))) ?_
  apply @intoK.{0} _ (C × Z) _ instTopologicalSpaceProd _ _
  exact (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (g.hom.continuous.comp (continuous_snd.comp continuous_snd))

variable {l : ℕ} {K : Labels}

lemma label_homotopy [CompactSpace B] [CompactSpace U] [T2Space B] [T2Space U]
    {Y : BasedSpace.{0}}
    (p : BasedMap (stage G r q) U) (j : BasedMap C Y)
    (i : C(K.K,X)) (f : Map G r q d K.K)
    (z : C(Box l,B)) (hz : ∀ y ∈ Cube.boundary (Fin l), z y = B.point)
    {a b : BasedMap (smash B U) C}
    (h : a.hom.HomotopicRel b.hom {(smash B U).point})
    (s t : CubicalLoop (d+l) (smash Y (Spaces.plus X)))
    (ends : ∀ (x : V d) (y : V l),
      ∃ (w : stage G r q) (k : Spaces.plus K.K), f.f ↑x = smashPoint _ _ w k ∧
        s (inside (Fin.append x y)) = smashPoint Y (Spaces.plus X)
          (j (a (smashPoint B U (z (inside y)) (p w)))) (TheoriesSpec.plusMap i k) ∧
        t (inside (Fin.append x y)) = smashPoint Y (Spaces.plus X)
          (j (b (smashPoint B U (z (inside y)) (p w)))) (TheoriesSpec.plusMap i k)) :
    GenLoop.Homotopic s t := by
  obtain ⟨H⟩ := h
  let W := stage G r q
  let L := Spaces.plus K.K
  let : CompactSpace W := stage_compact G r q
  let : T2Space W := stage_haus G r q
  let : CompactSpace L := inferInstanceAs (CompactSpace (K.K ⊕ PUnit))
  let : T2Space L := inferInstanceAs (T2Space (K.K ⊕ PUnit))
  let D := I × Box (d+l)
  let y (u : D) := z (u.2 ∘ Fin.natAdd d)
  let x (u : D) := f.f (sphereMap d (u.2 ∘ Fin.castAdd l))
  have cy : Continuous y := z.continuous.comp (continuous_pi fun k =>
    (continuous_apply _).comp continuous_snd)
  have cx : Continuous x := f.f.continuous.comp ((sphereMap d).continuous.comp
    (continuous_pi fun k => (continuous_apply _).comp continuous_snd))
  let m (u : D) (w : W) := j (H (u.1,smashPoint B U (y u) (p w)))
  have cm : Continuous (fun v : D × W => m v.1 v.2) :=
    j.hom.continuous.comp (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((smashFacts B U).1.comp ((cy.comp continuous_fst).prodMk
        (p.hom.continuous.comp continuous_snd)))))
  have mb (u : D) (w : W) (e : y u = B.point ∨ w = W.point) : m u w = Y.point := by
    have e' : smashPoint B U (y u) (p w) = (smash B U).point :=
      smashBase (e.imp_right fun eq => (congrArg p.hom eq).trans p.point_eq)
    unfold m
    rw [e']
    exact (congrArg j.hom ((H.prop u.1 _ (Set.mem_singleton _)).trans a.point_eq)).trans j.point_eq
  let M (u : D) : BasedMap W Y := ⟨⟨m u,cm.comp (continuous_const.prodMk continuous_id)⟩,
    mb u _ (.inr rfl)⟩
  let F (u : D) := ThomLabels.smashMap (M u) (TheoriesSpec.plusMap i) (x u)
  have cf : Continuous F := (smash_continuous M (TheoriesSpec.plusMap i) cm).comp
    (continuous_id.prodMk cx)
  have bd (u : D) (e : u.2 ∈ Cube.boundary (Fin (d+l))) :
      F u = (smash Y (Spaces.plus X)).point := by
    obtain ⟨k,hk⟩ := e
    cases k using Fin.addCases with
    | left k =>
      have ex : x u = (Target G r q K.K).point :=
        (congrArg f.f (sphere_boundary _ ⟨k,hk⟩)).trans f.based
      unfold F
      rw [ex,BasedMap.point_eq]
    | right k =>
      have ey : y u = B.point := hz _ ⟨k,hk⟩
      obtain ⟨⟨w,k'⟩,hw⟩ := Quot.exists_rep (x u)
      unfold F
      rw [← hw]
      exact smashBase (X := Y) (A := Spaces.plus X) (x := m u w)
        (a := TheoriesSpec.plusMap i k') (.inl (mb u w (.inl ey)))
  have endpts (v : Box (d+l)) : F (0,v) = s v ∧ F (1,v) = t v := by
    rcases cube_cases v with hv|⟨w,rfl⟩
    · exact ⟨(bd _ hv).trans (GenLoop.boundary s _ hv).symm,
        (bd _ hv).trans (GenLoop.boundary t _ hv).symm⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := (appendEquiv (K := ℝ) (r := d) (s := l)).surjective w
    let u (t : I) : D := (t,inside (Fin.append v w))
    have ex (t) : x (u t) = f.f ↑v := by
      unfold x u
      simp only [Function.comp_def,inside,Fin.append_left]
      exact congrArg f.f (sphere_inside v)
    have ey (t) : y (u t) = z (inside w) := by
      simp [y,u,Function.comp_def,inside]
      rfl
    obtain ⟨a',k,e,es,et⟩ := ends v w
    change F (u 0) = s (inside (Fin.append v w)) ∧ F (u 1) = t (inside (Fin.append v w))
    rw [es,et]
    unfold F
    rw [ex,e]
    constructor
    · apply congrArg (fun p => smashPoint Y (Spaces.plus X) p (TheoriesSpec.plusMap i k))
      change m (u 0) a' = _
      unfold m
      rw [ey]
      exact congrArg j.hom (H.apply_zero _)
    · apply congrArg (fun p => smashPoint Y (Spaces.plus X) p (TheoriesSpec.plusMap i k))
      change m (u 1) a' = _
      unfold m
      rw [ey]
      exact congrArg j.hom (H.apply_one _)
  exact ⟨{ toFun := F
           continuous_toFun := cf
           map_zero_left := fun v => (endpts v).1
           map_one_left := fun v => (endpts v).2
           prop' := fun u v hv => (bd (u,v) hv).trans (GenLoop.boundary s _ hv).symm }⟩

end LabeledFamily

section Link
open StructuredZeroCore NormalTransport.Stages JointTopology.Bundles.Frames
open private smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable {F : Type} [RCLike F] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Raw F r N → T r N} {A : Tower F T ev}
  {k N l : ℕ} {K : Labels}

def Enlarges (a : Admissible G r q) (b : Admissible G (r+l) (q+l))
    (hl : CanAdd G l) (A : Tower F T ev) (k N : ℕ)
    (p : BasedMap (stage G r q) (compactify (T k N)))
    (j : BasedMap (A.level (k+1)) (E.obj.stage (r+l))) (c : F) (z : V l → F) : Prop :=
  ∀ (P : Grass G r q) (v : V q) (w : stage G r q), v ∈ P.space → Chart P v w →
    ∀ y : V l, ∃ (u : Frame F k N) (m : Std F k) (w' : stage G (r+l) (q+l)),
      p w = OnePoint.some (ev k N (u,m)) ∧
      Chart (grow (selfDatum P) hl).plane (Fin.append v y) w' ∧
      J _ _ b w' = j (A.rep (moreFrame u 1) (Fin.append m (fun _ : Fin 1 => c*z y)))

lemma lift_shift (a : Admissible G r q) (b : Admissible G (r+l) (q+l))
    (hl : CanAdd G l) (R : ThomRingSpec.Ring A) (k N : ℕ)
    (p : BasedMap (stage G r q) (compactify (T k N)))
    (j : BasedMap (A.level (k+1)) (E.obj.stage (r+l))) (c : F) (z : V l → F)
    (Z : C(Box l,OnePoint F)) (hz : ∀ y ∈ Cube.boundary (Fin l), Z y = ∞)
    (hi : ∀ y, Z (inside y) = OnePoint.some (z y))
    (hh : ShiftHomotopy R k N c) (he : Enlarges J a b hl A k N p j c z)
    (i : C(K.K,X)) (hd : d = n+r) {f : Map G r q d K.K}
    {g : Map G (r+l) (q+l) (d+l) K.K} (fg : Susp f g)
    (s : CubicalLoop (d+l) ((spectrum E X).stage (r+l)))
    (hs : ∀ (x : V d) (y : V l) (w : stage G r q) (t : Spaces.plus K.K), f.f ↑x = smashPoint _ _ w t →
      s (inside (Fin.append x y)) = smashPoint _ (Spaces.plus X)
        (j (shift R k (z y) (towerMap A k N (p w)))) (TheoriesSpec.plusMap i t)) :
    GenLoop.Homotopic s (stageLoop J (n := n) (X := X)
      ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩) := by
  let : T2Space (compactify (T k N)) := A.haus k N
  let : CompactSpace (compactify (T k N)) := inferInstanceAs (CompactSpace (OnePoint (T k N)))
  let : T2Space (compactify F) := inferInstanceAs (T2Space (OnePoint F))
  let : CompactSpace (compactify F) := inferInstanceAs (CompactSpace (OnePoint F))
  obtain ⟨u,v,h,hu⟩ := hh
  apply label_homotopy (B := compactify F) p j i f Z hz (a := u) (b := v) h
  intro x y
  let m := ThomLabels.smashMap (J _ _ b) (TheoriesSpec.plusMap i)
  have eg : stageLoop J (n := n) (X := X) ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩
      (inside (Fin.append x y)) = m (g.f ↑(Fin.append x y)) :=
    congrArg m.hom (cube_inside g.f g.based _)
  by_cases e : f.f ↑x = (Target G r q K.K).point
  · have ex : f.f ↑x = smashPoint (stage G r q) (Spaces.plus K.K)
        (stage G r q).point (Spaces.plus K.K).point := e.trans (smashBase (.inr rfl)).symm
    refine ⟨_,_,ex,?_,?_⟩
    · refine (hs x y _ _ ex).trans ?_
      exact (smashBase (.inr (TheoriesSpec.plusMap i).point_eq)).trans
        (smashBase (.inr (TheoriesSpec.plusMap i).point_eq)).symm
    · refine eg.trans ?_
      rw [(fg x y).1 e,m.point_eq]
      exact (smashBase (.inr (TheoriesSpec.plusMap i).point_eq)).symm
  obtain ⟨P,w,t,hw⟩ := reads_exists a _ e
  have hg := susp_read hl fg x y hw
  obtain ⟨hv,w₀,hw₀,ex⟩ := hw
  obtain ⟨u₀,v₀,w₁,ep,ec,ej⟩ := he P w w₀ hv hw₀ y
  have ey : g.f ↑(Fin.append x y) = smashPoint _ (Spaces.plus K.K) w₁ (Sum.inl t) :=
    Result44.same_reads hg ⟨hg.1,w₁,ec,rfl⟩
  obtain ⟨eu,ev'⟩ := hu u₀ v₀ (z y)
  refine ⟨w₀,Sum.inl t,ex,?_,?_⟩
  · refine (hs x y _ _ ex).trans ?_
    rw [ep]; erw [hi y]
    exact congrArg (fun h => smashPoint (E.obj.stage (r+l)) (Spaces.plus X) (j h) (Sum.inl (i t))) eu.symm
  · refine eg.trans ?_
    rw [ey,ep]; erw [hi y]
    exact congrArg (fun h => smashPoint (E.obj.stage (r+l)) (Spaces.plus X) h (Sum.inl (i t)))
      (ej.trans (congrArg j.hom ev'.symm))

end Link

section RealCharts
open StructuredZeroCore StructuredPerturbation NormalTransport.Stages
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open JointGeometry.UniversalBundle hiding onSphere
open IsotopyLift (joined joined_left joined_right std topL)

def realZ (r : ℕ) (y : V 1) := (-1 : ℝ)^r * y 0

lemma real_append (y : V 1) :
    (fun _ : Fin 1 => (-1 : ℝ)^r * realZ r y) = y := by
  funext i
  fin_cases i
  unfold realZ
  rw [← mul_assoc,← mul_pow]
  simp

lemma o_enlarges (A : Otower) (e : ∀ r, E.obj.stage r = A.level r)
    (a : Admissible .O r q) (b : Admissible .O (r+1) (q+1)) :
    Enlarges (oMaps A e) a b (by simp [CanAdd]) A r q (diskMap A r q)
      (moveBased (e _).symm) ((-1)^r) (realZ r) := by
  intro P v z hv hz y
  obtain ⟨p,_,rfl,he,hv'⟩ := hz
  rw [he] at hv
  let x : RealTotal r q := ⟨(p.val.val.1,v),(memPlane _ _).mp hv⟩
  have hx : p = shrinkReal x := Subtype.ext (Subtype.ext (Prod.ext rfl hv'))
  obtain ⟨⟨t,w⟩,ht⟩ := matrixEval_surj x
  have planeEq : P.space = plane (matrixBase t) :=
    he.trans (congrArg (fun z : RealTotal r q => plane z.val.1) ht.symm)
  have vec : v = truncOp t w := congrArg (fun z => z.val.2) ht.symm
  let u := moreFrame t 1
  let m := Fin.append w y
  let s := matrixEval (u,m)
  refine ⟨t,w,diskClass JointGeometry.UniversalBundle.onSphere (shrinkReal s),?_,
    ⟨shrinkReal s,?_,rfl,?_,?_⟩,?_⟩
  · rw [hx,← ht,disk_eval]
  · intro h
    have k := round_len s
    change squaredLength (shrinkReal s).val.val.2 = 1 at h
    rw [h,sub_self] at k
    exact (inv_pos.mpr (show 0 < 1 + squaredLength s.val.2 by
      linarith [squaredLength_nonneg s.val.2])).ne k
  · apply sum_space (coords_std _) (grow_order (selfDatum P) _) _ (planeRank _)
    intro x hx y'
    change x ∈ P.space at hx
    rw [planeEq,matrix_plane] at hx
    obtain ⟨v,rfl⟩ := hx
    change _ ∈ plane (matrixBase u)
    rw [matrix_plane]
    exact ⟨Fin.append v y',funext (more_eval t v y')⟩
  · change (Real.sqrt (1+squaredLength (truncOp u m)))⁻¹ • (truncOp u m) = _
    rw [show truncOp u m = Fin.append (truncOp t w) y from funext (more_eval t w y),vec]
  · rw [real_append]
    exact congrArg (fun z => moveBased (e _).symm (towerMap A (r+1) (q+1) z))
      (disk_eval A u m)


lemma so_enlarges (A : SOtower) (e : ∀ r, E.obj.stage r = A.level r)
    (a : Admissible .SO r q) (b : Admissible .SO (r+1) (q+1)) :
    Enlarges (soMaps A e) a b (by simp [CanAdd]) A r q (BasedMap.id _)
      (moveBased (e _).symm) ((-1)^r) (realZ r) := by
  intro P v z _ hz y
  obtain ⟨t,w,B,rfl,col,pos,vec⟩ := hz
  let h : CanAdd .SO 1 := by simp [CanAdd]
  let u := moreFrame t 1
  refine ⟨t,w,OnePoint.some (evaluateOriented (u,Fin.append w y)),rfl,
    ⟨u,Fin.append w y,joined B (std 1),rfl,?_,?_,?_⟩,?_⟩
  · intro j i
    change (joined B (std 1) j).val i = (moreFrame t 1).eval (Pi.single j 1) i.val
    cases j using Fin.addCases with
    | left k =>
      have hk : (Pi.single (Fin.castAdd 1 k) 1 : V (r+1)) =
          Fin.append (Pi.single k 1) (0 : V 1) := by
        funext j
        cases j using Fin.addCases <;> simp [Pi.single_apply,Fin.ext_iff] <;> omega
      rw [joined_left,hk,more_eval,show (B k).val = _ from funext (col k)]
      rfl
    | right k =>
      have hk : (Pi.single (Fin.natAdd r k) 1 : V (r+1)) =
          Fin.append (0 : V r) (Pi.single k 1) := by
        funext j
        cases j using Fin.addCases <;> simp [Pi.single_apply,Fin.ext_iff] <;> omega
      rw [joined_right,hk,more_eval,map_zero]
      simp [std,Pi.basisFun_apply]
      rfl
  · let D := selfDatum P
    let C := (std 1).map (topL 1).symm
    have hc : C.map (topL 1) = std 1 := by ext; simp [C]
    have hb : B.map D.iso = B := by ext; simp [D,selfDatum]
    have H := grow_sign D h B C
    rw [coord_sign h rfl,hc] at H
    unfold orient at H
    rw [hb,pos] at H
    change (grow D h).plane.sign ((joined B (std 1)).map (sumIso D 1)) = _ at H
    have he := sum_frame D B (std 1)
    erw [hb] at he
    have H := (congrArg (grow D h).plane.sign he.symm).trans H
    exact H.trans (by simp [IsotopyLift.sgn])
  · intro i
    change _ = (moreFrame t 1).eval (Fin.append w y) i.val
    rw [more_eval,show v = _ from funext vec]
  · rw [real_append]
    rfl

end RealCharts

section LineSteps
open StructuredZeroCore NormalTransport.Stages JointTopology.Bundles.Frames
variable {K : Labels}

def time (x : ℝ) : I := (axis.symm x).val

lemma time_zero (x : ℝ) : time x ≠ 0 := (axis.symm x).property.1.ne'
lemma time_one (x : ℝ) : time x ≠ 1 := (axis.symm x).property.2.ne
lemma chart_time (x : ℝ) : chart (time x) = x := axis.apply_symm_apply x

lemma time_neg (x : ℝ) : σ (time x) = time (-x) := by
  let a : Ioo (0:I) 1 := ⟨σ (time x),
    lt_of_le_of_ne bot_le (Ne.symm (mt unitInterval.symm_eq_zero.mp (time_one x))),
    lt_of_le_of_ne le_top (mt unitInterval.symm_eq_one.mp (time_zero x))⟩
  suffices a = axis.symm (-x) from congrArg Subtype.val this
  apply axis.injective
  rw [axis.apply_symm_apply]
  change chart (σ (time x)) = -x
  conv => rhs; rw [← chart_time x]
  unfold chart
  rw [unitInterval.coe_symm_eq]
  ring_nf

def lineZ (r : ℕ) : C(Box 1,OnePoint ℝ) :=
  let e := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).trans
    (if Even r then Homeomorph.refl ℝ else Homeomorph.neg ℝ)
  (⟨_,e.onePointCongr.continuous⟩ : C(S 1,OnePoint ℝ)).comp (sphereMap 1)

lemma lineZ_edge (r : ℕ) (x : Box 1) (hx : x ∈ Cube.boundary (Fin 1)) :
    lineZ r x = ∞ := by
  simp only [lineZ,ContinuousMap.comp_apply,sphere_boundary x hx]
  rfl

lemma lineZ_inside (r : ℕ) (y : V 1) :
    lineZ r (inside y) = OnePoint.some (realZ r y) := by
  simp only [lineZ,ContinuousMap.comp_apply,sphere_inside,realZ]
  split
  · rename_i h
    rw [h.neg_one_pow,one_mul]
    rfl
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_mul]
    rfl

def realTurn (r : ℕ) (s : CubicalLoop (d+1) W) :=
  if Even r then s else GenLoop.symmAt (Fin.last d) s

lemma turn_signed {s t : CubicalLoop (d+1) W}
    (h : GenLoop.Homotopic (realTurn r s) t) : Signed r (r+1) s t := by
  unfold Signed
  unfold realTurn at h
  by_cases e : Even r
  · rw [ite_eq_left e] at h
    rw [ite_eq_left (by simp only [Nat.even_iff] at *; omega)]
    exact h
  · rw [ite_eq_right e] at h
    rw [ite_eq_right (by simp only [Nat.even_iff] at *; omega)]
    exact ⟨_,h⟩

lemma turn_apply (a : CubicalLoop d ((spectrum E X).stage r)) (x : V d) (y : V 1) :
    realTurn r (advanceBy (spectrum E X) a 1) (inside (Fin.append x y)) =
    steps E X r (suspMk _ (time (realZ r y)) (a (inside x))) := by
  have ev (u : Box (d+1)) :
      advanceBy (spectrum E X) a 1 u = steps E X r
        (suspMk _ (u (Fin.last d)) (a (Fin.init u))) := rfl
  have e (i : Fin d) : inside (Fin.append x y) i.castSucc = inside x i := by
    change time (Fin.append x y (Fin.castAdd 1 i)) = _
    rw [Fin.append_left]; rfl
  have l : inside (Fin.append x y) (Fin.last d) = time (y 0) := by
    change time (Fin.append x y (Fin.natAdd d 0)) = _
    rw [Fin.append_right]
  unfold realTurn realZ
  split
  · rename_i h
    rw [ev,l,h.neg_one_pow,one_mul,show Fin.init (inside (Fin.append x y)) = inside x from funext e]
  · rename_i h
    let u : Box (d+1) := fun j => if j = Fin.last d then σ (inside (Fin.append x y) (Fin.last d)) else inside (Fin.append x y) j
    have eu : Fin.init u = inside x := by
      funext i
      simp [Fin.init,u,e]
    have hu : u (Fin.last d) = time (-y 0) := by simp [u,l,time_neg]
    change advanceBy (spectrum E X) a 1 u = _
    rw [ev,eu,hu,(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_mul]

lemma stage_at (a : Admissible G r q) (hd : d = n+r) (i : C(K.K,X))
    (f : Map G r q d K.K) (x : V d) (w : stage G r q) (t : Spaces.plus K.K)
    (h : f.f ↑x = smashPoint _ _ w t) :
    stageLoop J (n := n) (X := X) ⟨K,i,r,q,d,hd,a,f⟩ (inside x) =
    smashPoint _ _ (J r q a w) (TheoriesSpec.plusMap i t) :=
  congrArg (ThomLabels.smashMap (J r q a) (TheoriesSpec.plusMap i)).hom
    ((cube_inside f.f f.based x).trans h)

lemma real_line {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Raw ℝ r N → T r N} {A : Tower ℝ T ev}
    (maps : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1)))
    (R : ThomRingSpec.Ring A)
    (step : ∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x, maps r (suspMk _ t x) = shift R r (chart t) x)
    (hh : ∀ r N, ShiftHomotopy R r N ((-1)^r)) (hl : CanAdd G 1)
    (p : ∀ r q, BasedMap (stage G r q) (compactify (T r q)))
    (J : Inclusions G ⟨⟨A.level,maps⟩,A.cg⟩)
    (hj : ∀ r q a w, J r q a w = towerMap A r q (p r q w))
    (he : ∀ r q (a : Admissible G r q) (b : Admissible G (r+1) (q+1)),
      Enlarges J a b hl A r q (p r q) (BasedMap.id _) ((-1)^r) (realZ r)) :
    LineComparison J 1 := by
  intro n r q d X _ K i hd a b f g fg
  let E : SequentialSpectrum.{0} := ⟨⟨A.level,maps⟩,A.cg⟩
  apply turn_signed
  apply lift_shift J a b hl R r q (p r q) (BasedMap.id _) _ (realZ r)
    (lineZ r) (lineZ_edge r) (lineZ_inside r) (hh r q) (he r q a b) i hd fg
  intro x y w t h
  refine (turn_apply (E := E) (X := X) _ x y).trans ?_
  rw [stage_at J a hd i f x w t h]
  refine (labeled E X r _ _ _).trans ?_
  exact congrArg (fun v => smashPoint (A.level (r+1)) (Spaces.plus X) v (TheoriesSpec.plusMap i t))
    ((step r _ (time_zero _) (time_one _) (J r q a w)).trans (by rw [hj,chart_time]; rfl))

end LineSteps

section ComplexCharts
open StructuredZeroCore NormalTransport.Stages JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass

def complexZ (y : V 2) : ℂ := ⟨y 1,-y 0⟩

lemma complex_append (y : V 2) :
    (fun _ : Fin 1 => Complex.I * complexZ y) = packComplex even_two y := by
  funext i
  fin_cases i
  apply Complex.ext <;> simp [complexZ,packComplex] <;> rfl

def uLevel (A : Utower) (e : ∀ k, E.obj.stage (2*k) = A.level k)
    {r k : ℕ} (h : r = 2*k) : BasedMap (A.level k) (E.obj.stage r) :=
  moveBased ((congrArg E.obj.stage h).trans (e k)).symm

lemma u_read (A : Utower) (e : ∀ k, E.obj.stage (2*k) = A.level k)
    (a : Admissible .U r q) {k N : ℕ} (hr : r = 2*k) (hq : q/2 = N)
    (P : Grass .U r q) (v : V q) (t : Frame ℂ k N) (w : Std ℂ k)
    (hp : (P.space : Set (V q)) = realify q '' (LinearMap.range t.eval : Set (ℕ → ℂ)))
    (hv : v = realify q (t.eval w)) :
    ∃ z, Chart P v z ∧ uMaps A e r q a z = uLevel A e hr (A.rep t w) := by
  have hk : k = r/2 := by omega
  subst k N
  exact ⟨OnePoint.some (evaluate (t,w)),⟨evaluate (t,w),rfl,hp,hv⟩,rfl⟩

lemma u_enlarges (A : Utower) (e : ∀ k, E.obj.stage (2*k) = A.level k)
    (a : Admissible .U r q) (b : Admissible .U (r+2) (q+2))
    (hr : r+2 = 2*(r/2+1)) :
    Enlarges (uMaps A e) a b (fun _ => even_two) A (r/2) (q/2) (BasedMap.id _)
      (uLevel A e hr) Complex.I complexZ := by
  intro P v z _ hz y
  obtain ⟨p,rfl,hp,rfl⟩ := hz
  obtain ⟨⟨t,w⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (r/2) (q/2)) Charts.span_surjective p
  obtain ⟨hr',hq⟩ := a.2.2 rfl
  have hP := @complex_base (r+2) (q+2) (hr'.add even_two) (hq.add even_two)
  rw [show (r+2)/2 = r/2+1 by omega,show (q+2)/2 = q/2+1 by omega] at hP
  obtain ⟨Q,hQ⟩ := hP (moreFrame t 1)
  let h : CanAdd .U 2 := fun _ => even_two
  have H : (grow (selfDatum P) h).plane.space = Q.space := by
    apply sum_space (coords_std h) (grow_order (selfDatum P) h) _ Q.rank
    intro x hx y
    change x ∈ (P.space : Set _) at hx
    rw [hp] at hx
    obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hx
    change _ ∈ (Q.space : Set (V (q+2)))
    rw [hQ]
    exact ⟨_,⟨Fin.append v (packComplex even_two y),rfl⟩,more_complex hq even_two t v y⟩
  have hn : (q+2)/2 = q/2+1 := by omega
  obtain ⟨z,hz,hj⟩ := u_read A e b hr hn (grow (selfDatum P) h).plane
    (Fin.append (realify q (t.eval w)) y) (moreFrame t 1)
    (Fin.append w (packComplex even_two y)) (by rw [H]; exact hQ)
    (more_complex hq even_two t w y).symm
  refine ⟨t,w,z,rfl,hz,?_⟩
  rw [complex_append]
  exact hj
end ComplexCharts

section PairSteps
open StructuredZeroCore

def complexHomeo : V 2 ≃ₜ ℂ where
  toFun := complexZ
  invFun z := ![-z.im,z.re]
  left_inv y := by funext i; fin_cases i <;> simp [complexZ]
  right_inv z := by simp [complexZ]
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun y : V 2 => (y 1,-y 0)) by fun_prop)
  continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

def pairZ : C(Box 2,OnePoint ℂ) :=
  (⟨_,complexHomeo.onePointCongr.continuous⟩ : C(S 2,OnePoint ℂ)).comp (sphereMap 2)

lemma pairZ_edge (x : Box 2) (hx : x ∈ Cube.boundary (Fin 2)) : pairZ x = ∞ := by
  simp only [pairZ,ContinuousMap.comp_apply,sphere_boundary x hx]
  rfl

lemma pairZ_inside (y : V 2) : pairZ (inside y) = OnePoint.some (complexZ y) := by
  simp only [pairZ,ContinuousMap.comp_apply,sphere_inside]
  rfl

lemma pair_apply (a : CubicalLoop d ((spectrum E X).stage r)) (x : V d) (y : V 2) :
    GenLoop.symmAt (Fin.natAdd d (0 : Fin 2)) (advanceBy (spectrum E X) a 2)
      (inside (Fin.append x y)) =
    steps E X (r+1) (suspMk _ (time (y 1))
      (steps E X r (suspMk _ (time (-y 0)) (a (inside x))))) := by
  let i := Fin.natAdd d (0 : Fin 2)
  let v := inside (Fin.append x y)
  let u : Box (d+2) := fun j => if j = i then σ (v i) else v j
  have hv : v i = time (y 0) := by
    change time (Fin.append x y (Fin.natAdd d 0)) = _
    rw [Fin.append_right]
  have e : Fin.init (Fin.init u) = inside x := by
    funext j
    change u (Fin.castAdd 2 j) = _
    have ne : Fin.castAdd 2 j ≠ i := by simp [i,Fin.ext_iff]; omega
    rw [show u (Fin.castAdd 2 j) = v _ from ite_eq_right ne]
    change time (Fin.append x y (Fin.castAdd 2 j)) = _
    rw [Fin.append_left]; rfl
  have e₁ : Fin.init u (Fin.last d) = time (-y 0) := by
    change u i = _
    simp [u,hv,time_neg]
  have e₂ : u (Fin.last (d+1)) = time (y 1) := by
    have ne : Fin.natAdd d (1 : Fin 2) ≠ i := by simp [i]
    change u (Fin.natAdd d 1) = _
    rw [show u (Fin.natAdd d 1) = v _ from ite_eq_right ne]
    change time (Fin.append x y (Fin.natAdd d 1)) = _
    rw [Fin.append_right]
  change steps E X (r+1) (suspMk _ (u (Fin.last (d+1)))
    (steps E X r (suspMk _ (Fin.init u (Fin.last d)) (a (Fin.init (Fin.init u)))))) = _
  rw [e,e₁,e₂]

lemma step_move {A B C D : BasedSpace.{0}} (h : A = B) (k : C = D)
    {f : BasedMap (suspension A) C} {g : BasedMap (suspension B) D}
    (e : HEq f g) (t : I) (x : B) :
    f (suspMk _ t (moveBased h.symm x)) = moveBased k.symm (g (suspMk _ t x)) := by
  cases h; cases k; cases e; rfl

lemma two_steps (A : Utower) (m : ∀ r, BasedMap
    (suspension (suspension (A.level r))) (A.level (r+1))) (h : interleaves A.level m E)
    {k : ℕ} (hr : r = 2*k) (hr' : r+2 = 2*(k+1)) (t u : I) (x : A.level k) :
    E.obj.structureMap (r+1) (suspMk _ t (E.obj.structureMap r
      (suspMk _ u (uLevel A (fun l => (h l).1) hr x)))) =
      uLevel A (fun l => (h l).1) hr' (m k (suspMk _ t (suspMk _ u x))) := by
  subst r
  have g := step_move (h k).1 (h k).2.1 (h k).2.2.1 u x
  have f := step_move (h k).2.1 (h (k+1)).1 (h k).2.2.2 t (suspMk _ u x)
  exact (congrArg (fun v => E.obj.structureMap (2*k+1) (suspMk _ t v)) g).trans f


lemma complex_line (A : Utower) (m : ∀ r, BasedMap
    (suspension (suspension (A.level r))) (A.level (r+1)))
    (hm : ComplexShifts A m) (h : interleaves A.level m E) :
    LineComparison (uMaps (E := E) A (fun k => (h k).1)) 2 := by
  obtain ⟨R,_,_,step⟩ := hm
  intro n r q d X _ K i hd a b f g fg
  have hr : r = 2*(r/2) := (Nat.mul_div_cancel' (Even.two_dvd (a.2.2 rfl).1)).symm
  have hr' : r+2 = 2*(r/2+1) := by omega
  let e : ∀ k, E.obj.stage (2*k) = A.level k := fun k => (h k).1
  let J := uMaps (E := E) A e
  unfold Signed
  rw [ite_eq_right (by simp only [Nat.even_iff]; omega)]
  refine ⟨Fin.natAdd d (0 : Fin 2),?_⟩
  apply lift_shift J a b (fun _ => even_two) R (r/2) (q/2) (BasedMap.id _)
    (uLevel A e hr') Complex.I complexZ pairZ pairZ_edge pairZ_inside
    (u_shift R _ _) (u_enlarges A e a b hr') i hd fg
  intro x y w t ex
  refine (pair_apply (E := E) (X := X) _ x y).trans ?_
  rw [stage_at J a hd i f x w t ex]
  rw [labeled E X r,labeled E X (r+1)]
  let v := towerMap A (r/2) (q/2) w
  have st := two_steps A m h hr hr' (time (y 1)) (time (-y 0)) v
  have ht := step (r/2) (time (y 1)) (time (-y 0)) (time_zero _) (time_one _)
    (time_zero _) (time_one _) v
  rw [chart_time,chart_time] at ht
  exact congrArg (fun z => smashPoint (E.obj.stage (r+2)) (Spaces.plus X) z
    (TheoriesSpec.plusMap i t)) (st.trans (congrArg (uLevel A e hr').hom ht))

end PairSteps

theorem comparison : Result44Spec.stableComparison := by
  apply comparison_of_shifts
  · intro A maps hm
    obtain ⟨R,_,_,step⟩ := hm
    apply positive_real _ (by simp)
    exact real_line maps R step (o_shift R) (by simp [NormalTransport.Stages.CanAdd])
      (diskMap A) _ (fun _ _ _ _ => rfl)
      (fun _ _ a b => o_enlarges (E := ⟨⟨A.level,maps⟩,A.cg⟩) A (fun _ => rfl) a b)
  · intro A maps hm
    obtain ⟨R,_,_,step⟩ := hm
    apply positive_real _ (by simp)
    exact real_line maps R step (so_shift R) (by simp [NormalTransport.Stages.CanAdd])
      (fun _ _ => BasedMap.id _) _ (fun _ _ _ _ => rfl)
      (fun _ _ a b => so_enlarges (E := ⟨⟨A.level,maps⟩,A.cg⟩) A (fun _ => rfl) a b)
  · intro A maps hm E h
    exact positive_complex _ (complex_line A maps hm h)

end IndexGeometry.TOP05.PTStable
