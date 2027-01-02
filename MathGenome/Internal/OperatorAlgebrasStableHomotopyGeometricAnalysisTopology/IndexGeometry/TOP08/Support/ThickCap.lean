import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickCapIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickCapPull
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickCapDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickCapInterchange

noncomputable section
namespace IndexGeometry.TOP08.ThickCap
open Classical LocalSpec DualCells Structures ContinuousMap P202Specs.SingularChains
open P202Specs.AlexanderWhitney
universe v
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {n k j q p m : ℕ}
set_option backward.isDefEq.respectTransparency false

lemma move_triangle (L : System.{0,v} X) (s : S X n) (x y z : D n)
    (a : L.F (eval s y)) :
    move L s x z ((move L s x y).symm a) = move L s y z a := by
  have h : (move L s x y).trans (move L s y z) = move L s x z :=
    FlagComparison.move_comp L s (ContinuousMap.id _) x y z
  rw [← h, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

lemma same_cap (L : System.{0,v} X) (e : p+q=n) (a : Co L p) (x : ZChain X n) :
    PDSpec.cap (X := TopCat.of X) L e a x = cap L e a x := by
  rw [PDSpec.cap,Finsupp.llift_apply,Finsupp.lift_apply,cap]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun t : Cn L q => x s • t)
  apply congrArg (incl L (back e s))
  exact move_triangle L s (base n)
    ((SimplexCategory.toTop₀.map (intervalInclusion 0 p n (by omega))).hom (base p))
    ((SimplexCategory.toTop₀.map (intervalInclusion p q n e.le)).hom (base q))
    (a (front e s))

lemma base_duality (L : System.{0,v} X) (x : PDSpec.cycles (X := TopCat.of X) ∅ n)
    (hx : PDSpec.orientedSpace.{0,v} (TopCat.of X) n (PDSpec.cls x)) :
    duality L ∅ ∅ x.val := by
  have h := (hx x rfl L).1
  refine ⟨?_,fun i hi => by cases i <;> exact (h.2 _ hi).1,fun i hi => by cases i <;> exact (h.2 _ hi).2⟩
  intro i j e
  have H := h.1 i j e
  simp only [same_cap] at H
  cases i <;> cases j <;> exact H

variable {L : System.{0,v} X} {B : Set X}

lemma neg_bounds {x : Cn L q} (h : bounds L B x) : bounds L B (-x) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨-w,?_⟩
  rw [map_neg,show -x - -d L q w = -(x - d L q w) by abel]
  intro s hs
  change -((x - d L q w) s) = 0
  rw [hw s hs,neg_zero]

lemma via {x y z : Cn L q} (h : bounds L B (x-y)) (g : bounds L B (y-z)) :
    bounds L B (x-z) := by
  simpa only [sub_add_sub_cancel] using bounds_add h g

lemma equivalent {x y : Cn L q} (h : bounds L B (x-y)) :
    bounds L B x ↔ bounds L B y := by
  constructor
  · intro g
    simpa only [neg_sub,sub_add_cancel] using bounds_add (neg_bounds h) g
  · intro g
    simpa only [sub_add_cancel] using bounds_add h g

/-- Relative duality on the thickening identifies a class in degree j with
an absolute cochain class of degree m-j. In the common range the signed
pullback and cap interchange identify its image with the base duality map.
Outside that range one of the high-degree vanishing clauses applies. -/
theorem shift_of_comparisons (hp : pullComparison.{v}) (hc : capComparison.{v})
    (hd : projectDescent.{v}) (r : HomotopyEquiv N X) (A : Set N)
    (e : k+n=m) (z : ZChain N m) (hz : relCycle A z) (x : ZChain X n)
    (U : Co (integers N) k) (hu : normalized r.toFun A e z x U)
    (L : System.{0,v} X) (hn : duality (pull r.toFun L) ∅ A z)
    (hx : duality L ∅ ∅ x) : shiftedIso r.toFun A U L := by
  constructor
  · intro j q u
    have desc := hd r.toFun L A u U hu.1
    by_cases h : n < q
    · refine ⟨fun y hy => ⟨(desc y).1 hy,fun _ => hn.2.2 j (by omega) y hy,
        (desc y).2⟩,?_⟩
      intro t ht
      refine ⟨0,?_,?_⟩
      · cases j with
        | zero => trivial
        | succ j =>
          change onSet _ _ (d _ j 0)
          rw [map_zero]
          exact fun _ _ => rfl
      · rw [map_zero,sub_zero]
        exact hx.2.2 q h t ht
    let p := n-q
    have w : p+q=n := by dsimp [p]; omega
    have vj : p+j=m := by omega
    obtain ⟨injN,surN⟩ := hn.1 p j vj
    obtain ⟨injX,surX⟩ := hx.1 p q w
    obtain ⟨injP,surP⟩ := hp r L k p
    have cmp := hc r.toFun L A e u vj w z x U hz hu
    constructor
    · intro y hy
      refine ⟨(desc y).1 hy,?_,(desc y).2⟩
      intro hzero
      obtain ⟨b,hb,hyb⟩ := surN y hy
      obtain ⟨a,ha,hba⟩ := surP b hb
      obtain ⟨hpa,he⟩ := injP a ha
      have hya := via hyb ((cap_classes_iff hn vj hb hpa).mpr hba)
      have hy' := (desc _).2 hya
      rw [map_sub] at hy'
      have ha0 := (equivalent (via hy' (cmp a ha))).mp hzero
      exact (equivalent hya).mpr ((injN _ hpa).2.mpr (he.mpr ((injX _ ha).2.mp ha0)))
    · intro t ht
      obtain ⟨a,ha,hta⟩ := surX t ht
      refine ⟨_,(injN _ (injP a ha).1).1,via hta ?_⟩
      simpa only [neg_sub] using neg_bounds (cmp a ha)
  · intro j hj y hy
    let p := m-j
    have vj : p+j=m := by dsimp [p]; omega
    obtain ⟨a,ha,hya⟩ := (hn.1 p j vj).2 y hy
    obtain ⟨b,hb,hab⟩ := (hp r L k p).2 a ha
    obtain ⟨hpb,he⟩ := (hp r L k p).1 b hb
    have hyb := via hya ((cap_classes_iff hn vj ha hpb).mpr hab)
    exact (equivalent hyb).mpr (((hn.1 p j vj).1 _ hpb).2.mpr
      (he.mpr (hx.2.1 p (by dsimp [p]; omega) b hb)))

theorem assemble (hnorm : normalization)
    (hp : pullComparison.{v}) (hc : capComparison.{v}) (hd : projectDescent.{v})
    (hp0 : pullComparison.{0}) (hc0 : capComparison.{0}) (hd0 : projectDescent.{0}) :
    statement.{v} := by
  intro M _ V K hf h ht z hz X _ r n k e x hx hx0
  obtain ⟨_,_,_,_,_,_,_,_,D⟩ := (capDualities.{v} M K hf h ht).2 z hz
  obtain ⟨_,_,_,_,_,_,_,_,D0⟩ := (capDualities.{0} M K hf h ht).2 z hz
  obtain ⟨ex,uniq⟩ := hnorm r (bd M) e z x (D0 (integers M)).2.2.1
  refine ⟨ex,fun U hu => ⟨uniq U hu,?_,?_⟩⟩
  · intro L
    exact shift_of_comparisons hp hc hd r _ e z hz.1 x.val U hu L
      (D (pull r.toFun L)).2.2.2.1 (base_duality L x hx)
  · intro b
    exact shift_of_comparisons hp0 hc0 hd0 r _ e z hz.1 x.val U hu (regular b)
      (D0 (pull r.toFun (regular b))).2.2.2.1 (base_duality _ x hx0)

/-- The normalized relative class induces the degree -k isomorphism.
The regular system uses the paths from the chosen basepoint as labels
for the sheets, with the entire inverse image of the boundary relative. -/
theorem thickCap : statement.{v} :=
  assemble integralNormalization pullProof.{v} interchange.{v} descentProof.{v}
    pullProof.{0} interchange.{0} descentProof.{0}

/-! The geometric interpretation of the regular system. A simplex in the
pullback cover consists of its simplex in N together with a lift of the
composite to the universal cover of X. Its initial sheet determines this
lift, including on every face. -/
namespace Cover
open P202Specs.Topology SubgroupCover JointTopology.Homotopy.HCover.Spec
open FlagComparison
variable (f : C(N,X)) (b : X)
abbrev Space := CoveringSpec.Pull f (endpoint (b := b) ⊥)
def down : C(Space f b,N) := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
def across : C(Space f b,Total b) := ⟨fun z => z.val.2,continuous_subtype_val.snd⟩

abbrev Sheets (n : ℕ) := Σ s : S N n, PathClass b (f (pt s))

def upstairs (u : Sheets f b n) : S (Space f b) n :=
  (simplexEquiv _ _).symm
    ⟨fun x => ⟨(eval u.1 x,liftMap (mapped f u.1) u.2 x), rfl⟩,
      ((eval u.1).continuous.prodMk (liftMap (mapped f u.1) u.2).continuous).subtype_mk _⟩

variable [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X)
include hs in
lemma upstairs_bijective : Function.Bijective (upstairs f b (n := n)) := by
  constructor
  · rintro ⟨s,a⟩ ⟨t,c⟩ e
    have he : s = t := congrArg (mapped (down f b)) e
    subst t
    have he' := congrArg (mapped (across f b)) e
    change liftSimplex (⟨mapped f s,a⟩ : Label b n) =
      liftSimplex (⟨mapped f s,c⟩ : Label b n) at he'
    exact congrArg (Sigma.mk s) (eq_of_heq (Sigma.mk.inj (lift_injective he')).2)
  · intro t
    let s := mapped (down f b) t
    let g := (across f b).comp (eval t)
    have initial (x : X) (y : Total b) (h : x = endpoint ⊥ y) :
        ∃ a : PathClass b x, mkClass ⊥ a = y := by
      subst x
      exact ⟨y.2.out,congrArg (Sigma.mk y.1) (Quotient.out_eq _)⟩
    obtain ⟨a,ha⟩ := initial (f (pt s)) (g (base n)) (eval t (base n)).property
    have he : liftMap (mapped f s) a = g := by
      apply same_lift hs
      · exact fun x => (eval t x).property
      · exact (lift_base (⟨mapped f s,a⟩ : Label b n)).trans ha
    refine ⟨⟨s,a⟩,(simplexEquiv _ _).injective ?_⟩
    ext x : 1
    exact Subtype.ext (Prod.ext rfl (DFunLike.congr_fun he x))

def sheetsEquiv (n : ℕ) : Sheets f b n ≃ S (Space f b) n :=
  Equiv.ofBijective _ (upstairs_bijective f b hs)

def chains (n : ℕ) : Cn (pull f (regular b)) n ≃+ ZChain (Space f b) n :=
  ((sigmaFinsuppAddEquivDFinsupp
    (η := fun s : S N n => PathClass b (f (pt s)))).symm).trans
      (Finsupp.domCongr (sheetsEquiv f b hs n))

lemma coefficient (y : Cn (pull f (regular b)) n) (u : Sheets f b n) :
    chains f b hs n y (upstairs f b u) = (show PathClass b (f (pt u.1)) →₀ ℤ from y u.1) u.2 := by
  let e := sheetsEquiv f b hs n
  change Finsupp.equivMapDomain e _ (e u) = _
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  rfl

lemma one_sheet (s : S N n) (a : PathClass b (f (pt s))) (c : ℤ) :
    chains f b hs n (incl (pull f (regular b)) s (Finsupp.single a c)) =
      Finsupp.single (upstairs f b (⟨s,a⟩ : Sheets f b n)) c := by
  let e := sheetsEquiv f b hs n
  let g := sigmaFinsuppAddEquivDFinsupp (η := fun s : S N n => PathClass b (f (pt s))) (N := ℤ)
  have h : g.symm (incl (pull f (regular b)) s (Finsupp.single a c)) =
      Finsupp.single (⟨s,a⟩ : Sheets f b n) c :=
    g.symm_apply_eq.mpr (sigmaFinsuppEquivDFinsupp_single (⟨s,a⟩ : Sheets f b n) c).symm
  change Finsupp.equivMapDomain e (g.symm _) = _
  rw [h,Finsupp.equivMapDomain_single]
  rfl

lemma support_iff (A : Set N) (y : Cn (pull f (regular b)) n) :
    onSet (pull f (regular b)) A y ↔ supported (down f b ⁻¹' A) (chains f b hs n y) := by
  rw [sup_iff]
  constructor
  · intro hy t ht
    obtain ⟨u,rfl⟩ := (upstairs_bijective f b hs).2 t
    rw [coefficient,hy u.1 ht]
    rfl
  · intro hy s h
    apply Finsupp.ext
    intro a
    exact (coefficient f b hs y (⟨s,a⟩ : Sheets f b n)).symm.trans (hy _ h)

omit [LocallyPathConnectedSpace X] in
lemma face_upstairs (s : S N (n+1)) (a : PathClass b (f (pt s))) (i : Fin (n+2)) :
    face i (upstairs f b (⟨s,a⟩ : Sheets f b (n+1))) =
      upstairs f b (⟨face i s,pathAt (mapped f s) a (faceInclusion i (base n))⟩ :
        Sheets f b n) := by
  apply (simplexEquiv _ _).injective
  ext x : 1
  exact Subtype.ext (Prod.ext rfl (congrArg (fun t : S (Total b) n => DualCells.eval t x) (lift_face (mapped f s) a i)))

lemma boundary_chains (y : Cn (pull f (regular b)) (n+1)) :
    chains f b hs n (d (pull f (regular b)) n y) =
      integralD (Space f b) n (chains f b hs (n+1) y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s x =>
    change PathClass b (f (pt s)) →₀ ℤ at x
    change chains f b hs n (d _ n (incl _ s x)) =
      integralD (Space f b) n (chains f b hs (n+1) (incl _ s x))
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single a c =>
      rw [d_incl, map_sum,one_sheet]
      rw [show ∀ t : S (Space f b) (n+1), integralD (Space f b) n (Finsupp.single t c) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i t) c from
          fun t => P202.SingularChains.boundary_single ℤ ℤ _ _ t c]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : edge (pull f (regular b)) s i (Finsupp.single a c) =
          Finsupp.single (pathAt (mapped f s) a (faceInclusion i (base n))) c :=
        edge_regular (mapped f s) a c i
      rw [map_zsmul,h,one_sheet,face_upstairs]

omit [LocallyPathConnectedSpace X] in
lemma back_lift (e : k+q=j) (s : S X j) (a : PathClass b (pt s)) :
    back e (liftSimplex (⟨s,a⟩ : Label b j)) =
      liftSimplex (⟨back e s,pathAt s a (CapSwap.block j k q e.le (base q))⟩ :
        Label b q) := by
  apply (simplexEquiv _ _).injective
  ext x : 1
  have h := pathAt_step s a ((PathConnectedSpace.somePath (base q) x).map
    (CapSwap.block j k q e.le).continuous)
  exact congrArg (mkClass ⊥) h.symm

/-- Evaluation of the pulled back relative class on the front of a lifted
simplex, followed by projection of its back to the cover of the base. -/
def capUp (e : k+q=j) (U : Co (integers N) k) :
    ZChain (Space f b) j →ₗ[ℤ] ZChain (Total b) q :=
  Finsupp.linearCombination ℤ fun t =>
    Finsupp.single (mapped (across f b) (back e t)) (U (mapped (down f b) (front e t)))

omit [LocallyPathConnectedSpace X] in
lemma capUp_eq (e : k+q=j) (U : Co (integers N) k) (t : ZChain (Space f b) j) :
    capUp f b e U t = integralImage (across f b) e
      (fun s => U (mapped (down f b) s)) t := by
  unfold capUp integralImage
  rw [Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [Finsupp.smul_single]
  rfl

theorem lift_project (e : k+q=j) (U : Co (integers N) k) (y : Cn (pull f (regular b)) j) :
    liftChains b q hs (project f (regular b) e U y) = capUp f b e U (chains f b hs j y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s x =>
    change PathClass b (f (pt s)) →₀ ℤ at x
    change liftChains b q hs (project f (regular b) e U (incl _ s x)) =
      capUp f b e U (chains f b hs j (incl _ s x))
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single a c =>
      rw [Descent.project_incl, map_zsmul,one_sheet,capUp,Finsupp.linearCombination_single]
      let v := CapSwap.block j k q e.le (base q)
      have h : Descent.tailChain f (regular b) s (Finsupp.single a c)
          (intervalInclusion k q j e.le) =
          incl (regular b) (back e (mapped f s)) (Finsupp.single (pathAt (mapped f s) a v) c) :=
        congrArg (incl (regular b) (back e (mapped f s))) (Finsupp.equivMapDomain_single
          (appendPath b ((Path.Homotopic.Quotient.mk
            (PathConnectedSpace.somePath (base j) v)).map (DualCells.eval (mapped f s)))) a c)
      rw [h,lift_single]
      change (U (front e s) : ℤ) • _ = c • Finsupp.single
        (back e (liftSimplex (⟨mapped f s,a⟩ : Label b j))) (U (front e s))
      rw [back_lift,Finsupp.smul_single,Finsupp.smul_single]
      exact congrArg (Finsupp.single _) (mul_comm (U (front e s) : ℤ) c)

private lemma classes {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : System.{0,0} Y} (A : Set Y) (B : Set Z) (E : ∀ i, Cn F i ≃+ ZChain Z i)
    (hd : ∀ i w, E i (d F i w) = integralD Z i (E (i+1) w))
    (ha : ∀ i w, onSet F A w ↔ supported B (E i w))
    (i : ℕ) (w : Cn F i) :
    (cycle F A w ↔ relCycle B (E i w)) ∧ (bounds F A w ↔ relZero B (E i w)) := by
  constructor
  · cases i with
    | zero => rfl
    | succ i =>
      change onSet F A _ ↔ supported B (integralD Z i (E (i+1) w))
      rw [← hd,← ha]
  · constructor
    · rintro ⟨t,ht⟩
      refine ⟨E _ t,?_⟩
      have h := (ha _ _).mp ht
      rw [map_sub,hd] at h
      exact h
    · rintro ⟨t,ht⟩
      obtain ⟨s,rfl⟩ := (E _).surjective t
      refine ⟨s,(ha _ _).mpr ?_⟩
      rw [map_sub,hd]
      exact ht

/-- Homology isomorphism for ordinary singular chains of the two total
spaces. All simplices over A, on every sheet, are relative. -/
def upstairsIso (A : Set N) (U : Co (integers N) k) : Prop :=
  (∀ j q (e : k+q=j),
    (∀ y : ZChain (Space f b) j, relCycle (down f b ⁻¹' A) y →
      relCycle ∅ (capUp f b e U y) ∧
      (relZero ∅ (capUp f b e U y) ↔ relZero (down f b ⁻¹' A) y)) ∧
    ∀ t : ZChain (Total b) q, relCycle ∅ t → ∃ y : ZChain (Space f b) j,
      relCycle (down f b ⁻¹' A) y ∧ relZero ∅ (t - capUp f b e U y)) ∧
  ∀ j < k, ∀ y : ZChain (Space f b) j, relCycle (down f b ⁻¹' A) y →
    relZero (down f b ⁻¹' A) y

include hs in
theorem liftIso (A : Set N) (U : Co (integers N) k) (h : shiftedIso f A U (regular b)) :
    upstairsIso f b A U := by
  have left := classes A (down f b ⁻¹' A) (chains f b hs)
    (fun _ => boundary_chains f b hs) (fun _ => support_iff f b hs A)
  have right := classes (F := regular b) ∅ (∅ : Set (Total b)) (fun i => liftChains b i hs)
    (fun _ => lift_d hs) (fun _ => lift_support hs (∅ : Set X))
  constructor
  · intro j q e
    constructor
    · intro y hy
      obtain ⟨w,rfl⟩ := (chains f b hs j).surjective y
      obtain ⟨hc,hb⟩ := (h.1 j q e).1 w ((left j w).1.mpr hy)
      rw [← lift_project,← (right q _).1,← (right q _).2,← (left j _).2]
      exact ⟨hc,hb⟩
    · intro t ht
      obtain ⟨z,rfl⟩ := (liftChains b q hs).surjective t
      obtain ⟨w,hw,he⟩ := (h.1 j q e).2 z ((right q z).1.mpr ht)
      refine ⟨_,(left j w).1.mp hw,?_⟩
      rw [← lift_project,← map_sub]
      exact (right q _).2.mp he
  · intro j hj y hy
    obtain ⟨w,rfl⟩ := (chains f b hs j).surjective y
    exact (left j w).2.mp (h.2 j hj w ((left j w).1.mpr hy))

open P202.Cellular

omit [LocallyPathConnectedSpace X] in
/-- For a connected CW base the second projection is the lifted equivalence
between simply connected covering spaces. The cap isomorphism uses its
actual action on ordinary singular simplices. -/
theorem universal [CWStructure X] [ConnectedSpace X] (r : HomotopyEquiv N X)
    (A : Set N) (U : Co (integers N) k) (h : shiftedIso r.toFun A U (regular b)) :
    Covering (down r.toFun b) ∧ SimplyConnectedSpace (Space r.toFun b) ∧
    Covering (endpoint (b := b) ⊥) ∧ SimplyConnectedSpace (Total b) ∧
    (∃ R : HomotopyEquiv (Space r.toFun b) (Total b), R.toFun = across r.toFun b) ∧
    upstairsIso r.toFun b A U := by
  obtain ⟨hl,_,hlocal,hcov⟩ := Covering.cw X
  obtain ⟨hsc,⟨hp,_⟩,_⟩ := hcov b
  obtain ⟨hd,R,hR⟩ := Covering.transport r _ hp
  exact ⟨hd,R.simplyConnectedSpace,hp,hsc,⟨R,ContinuousMap.ext hR⟩,
    liftIso r.toFun b hlocal A U h⟩

end Cover

/-- Specialization to ordinary relative homology of the universal covers
of a thickening and its connected finite Poincaré base. -/
theorem thickCapOnCovers (M : PLManifold) [CompactSpace M] {V : Type}
    (K : Structures.Complex V) (hf : K.faces.Finite) (h : Triangulation K M)
    (ht : PLTriangulation (patches M.data.atlas) K h)
    (z : ZChain M M.dim) (hz : fundamental (bd M) z)
    [P202.Cellular.CWStructure X] [ConnectedSpace X] (r : HomotopyEquiv M X)
    (e : k+n=M.dim) (x : PDSpec.cycles (X := TopCat.of X) ∅ n)
    (hx : PDSpec.finiteComplex.{0,0} (TopCat.of X) n (PDSpec.cls x))
    (U : Co (integers M) k) (hu : normalized r.toFun (bd M) e z x.val U)
    (b : X) : Cover.upstairsIso r.toFun b (bd M) U := by
  have H := thickCap.{0} M K hf h ht z hz X r n k e x hx.2 hx.2
  exact (Cover.universal b r (bd M) U ((H.2 U hu).2.2 b)).2.2.2.2.2

end IndexGeometry.TOP08.ThickCap
