import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import Batteries.Tactic.OpenPrivate

noncomputable section
open P202.Cellular P202.Attachments Set Topology P202Specs.Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HCWStep
open HReplacements.Spec HRel.Spec HMarkedDisk.Spec C1_2.Spec Spec
open private embedding slide points proj target from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private retract delay delay_self from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n : ℕ}

private lemma normalize [CWStructure Z] (i : Z → X) (hi : IsEmbedding i)
    (z : Z) (hz : z ∈ skeleton Z 0) (m : ℕ) (hn : n ≤ m)
    (a : relativeCube n (range i) ⟨i z,z,rfl⟩) :
    ∃ b : relativeCube n (range i) ⟨i z,z,rfl⟩, cls b = cls a ∧
      ∀ w, b.val (w,1) ∈ i '' skeleton Z m := by
  let e := hi.toHomeomorph
  obtain ⟨d,hd⟩ := HCubeSphere.disk n
  let F : C(Disk n,Z) := ⟨fun p => e.symm ((topFace a).val (d.symm p)),
    e.symm.continuous.comp ((topFace a).val.continuous.comp d.symm.continuous)⟩
  have old : z ∈ skeleton Z m := by
    simp only [skeleton,mem_iUnion] at hz ⊢
    obtain ⟨k,h,c,hc⟩ := hz
    exact ⟨k,by omega,c,hc⟩
  have side (w) (hw : w ∈ CubeBoundary n) : F (d w) = z := by
    change e.symm ((topFace a).val (d.symm (d w))) = _
    rw [d.symm_apply_apply,(topFace a).property w hw]
    exact e.symm_apply_apply z
  have bd (s : Sphere n) : F (boundaryInclusion n s) ∈ skeleton Z m := by
    let p := boundaryInclusion n s
    have h := side (d.symm p) ((hd _).mp (by rw [d.apply_symm_apply]; exact s.property))
    rw [d.apply_symm_apply] at h
    exact h.symm ▸ old
  obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton m n hn F bd
  let B : C(I × UnitCube n,X) := ⟨fun p => i (H (p.1,d p.2)),
    hi.continuous.comp (H.continuous.comp (continuous_fst.prodMk
      (d.continuous.comp continuous_snd)))⟩
  have b0 (w) : B (0,w) = a.val (w,1) := by
    change i (H (0,d w)) = _
    rw [H.apply_zero]
    change i (e.symm ((topFace a).val (d.symm (d w)))) = _
    rw [d.symm_apply_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ((topFace a).val w))
  have bs (w) (hw : w ∈ CubeBoundary n) (t : I) : B (t,w) = i z := by
    change i (H (t,d w)) = _
    rw [H.eq_fst t (show d w ∈ range (boundaryInclusion n) from
      ⟨⟨_,(hd w).mpr hw⟩,rfl⟩),side w hw]
  let c : ℝ → I := projIcc 0 1 zero_le_one
  have cc : Continuous c := continuous_projIcc
  have ci (s : I) : c s = s := projIcc_of_mem _ s.property
  have c0 : c 0 = 0 := ci 0
  have c1 : c 1 = 1 := ci 1
  let L (p : I × Box n) : ℝ := (1 + (p.1 : ℝ)) * p.2.2
  have cl : Continuous L := by unfold L; fun_prop
  let K : C(I × Box n,X) :=
    ⟨fun p => if L p ≤ 1 then a.val (p.2.1,c (L p)) else B (c (L p - 1),p.2.1),
      (a.val.continuous.comp (continuous_snd.fst.prodMk (cc.comp cl))).if_le
        (B.continuous.comp ((cc.comp (cl.sub continuous_const)).prodMk continuous_snd.fst))
        cl continuous_const (by
          intro p hp
          change L p = 1 at hp
          simp only [Function.comp_apply,hp,sub_self,c0,c1,b0])⟩
  have k0 (p : Box n) : K (0,p) = a.val p := by
    simp [K,L,p.2.property.2,ci]
  have kt (t : I) (w : UnitCube n) : K (t,w,1) = B (t,w) := by
    change (if L _ ≤ 1 then _ else _) = _
    have eq : L (t,w,1) = 1 + (t : ℝ) := by simp [L]
    rw [eq,add_sub_cancel_left,ci]
    split
    · next h =>
        have ht : t = 0 := Subtype.ext (by change (t:ℝ) = 0; linarith [t.property.1])
        rw [ht,b0]
        simp [c1]
    · rfl
  have adm (t : I) : admissible n (range i) ⟨i z,z,rfl⟩ (K.curry t) := by
    constructor
    · rintro ⟨w,y⟩ (hw|hy)
      · change (if L (t,w,y) ≤ 1 then _ else _) = i z
        split
        · exact a.property.1 _ (.inl hw)
        · exact bs w hw _
      · change y = 0 at hy
        subst y
        change K (t,w,0) = i z
        simpa [K,L,c0] using (show a.val (w,0) = i z from a.property.1 _ (.inr rfl))
    · rintro ⟨w,y⟩ (hy : y = 1)
      subst y
      change K (t,w,1) ∈ _
      rw [kt]
      exact ⟨_,rfl⟩
  refine ⟨⟨K.curry 1,adm 1⟩,Eq.symm (Quotient.sound ?_),?_⟩
  · exact ⟨{ toFun := K
             continuous_toFun := K.continuous
             map_zero_left := k0
             map_one_left := fun _ => rfl
             prop' := adm }⟩
  intro w
  change K (1,w,1) ∈ _
  rw [kt]
  exact ⟨g (d w),hg ⟨_,rfl⟩,congrArg i (H.apply_one _).symm⟩

section
variable [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Z] [CompactlyGeneratedSpace Y]

private lemma projWeak (f : C(Z,X)) :
    HPi.Spec.weakEquivalence (⟨_,proj f⟩ : C(cylinder f,X)) := by
  obtain ⟨D,h0,h1,-⟩ := slide f
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨⟨_,target f⟩,ContinuousMap.Homotopic.symm ?_,.refl _⟩
  exact ⟨{ toFun := fun p => D p.2 p.1
           continuous_toFun := D.uncurry.continuous.comp continuous_swap
           map_zero_left := h0
           map_one_left := h1 }⟩

private lemma compareCyl (f : C(Z,X)) (g : C(Y,X)) (i : C(Z,Y))
    (eq : g.comp i = f) :
    ∃ k : C(cylinder f,cylinder g), HPi.Spec.weakEquivalence k ∧
      (∀ z, k (cylinderIn f z) = cylinderIn g (i z)) ∧
      (∀ x, k (cylinderTarget f x) = cylinderTarget g x) ∧
      ∀ p, cylinderProj g (k p) = cylinderProj f p := by
  subst f
  let F : HCG.Spec.kProd Z I ⊕ X → cylinder g :=
    Sum.elim (fun p => cylinderPoint g (HCG.forgetK.symm
      (i (HCG.forgetK p).1,(HCG.forgetK p).2))) (cylinderTarget g)
  have cf : Continuous F := continuous_sum_dom.mpr
    ⟨(points g).comp ((i.continuous.comp HCGMaps.forgetContinuous.fst).prodMk
      HCGMaps.forgetContinuous.snd),target g⟩
  let k : C(cylinder (g.comp i),cylinder g) :=
    ⟨Quot.lift F (by
      intro a b h
      cases h with
      | identify z => exact Quot.sound (Glue.identify (i z))), continuous_quot_lift _ cf⟩
  have ep (p) : cylinderProj g (k p) = cylinderProj (g.comp i) p := by
    induction p using Quot.inductionOn with
    | h a => cases a <;> rfl
  refine ⟨k,?_,fun _ => rfl,fun _ => rfl,ep⟩
  let p : C(cylinder g,X) := ⟨_,proj g⟩
  have E : p.comp k = (⟨_,proj (g.comp i)⟩ : C(cylinder (g.comp i),X)) :=
    ContinuousMap.ext ep
  apply (HWeakLaws.twoOfThree k p).2.1 (projWeak g)
  rw [E]
  exact projWeak _

/-- Delay the cylinder deformation by the height of a prism retraction.
At time one both disks give literally the same map. -/
private lemma sameProjection (g : C(Y,X)) (a b : C(D n,cylinder g))
    (eq : ∀ p ∈ rim n, a p = b p)
    (pr : ∀ p, cylinderProj g (a p) = cylinderProj g (b p)) :
    a.HomotopicRel b (rim n) := by
  obtain ⟨e,he⟩ := HCubeSphere.disk (n+1)
  obtain ⟨R,hR,fix⟩ := retract e.symm (rim n) (fun z => by
    change _ ↔ z.val ∈ Sphere (n+1)
    simpa using (he (e.symm z)).symm)
  obtain ⟨S,s0,s1,-⟩ := slide g
  let K (f : C(D n,cylinder g)) : C(I × D n,cylinder g) :=
    ⟨fun p => S (f (R p.swap).1) (delay p.1 (R p.swap).2), by
      refine S.uncurry.continuous.comp (f := fun p : I × D n => (f (R p.swap).1,delay p.1 (R p.swap).2)) ?_
      unfold delay
      fun_prop⟩
  have deform (f : C(D n,cylinder g)) : f.HomotopicRel ((K f).curry 1) (rim n) := by
    have kfix (t : I) (z : D n) (hz : t = 0 ∨ z ∈ rim n) : K f (t,z) = f z := by
      change S (f (R (z,t)).1) (delay t (R (z,t)).2) = _
      rw [fix (z,t) hz]
      exact (congrArg (S (f z)) (delay_self t)).trans (s0 _)
    exact ⟨{ toFun := K f
             continuous_toFun := (K f).continuous
             map_zero_left := fun z => kfix 0 z (.inl rfl)
             map_one_left := fun _ => rfl
             prop' := fun t z hz => kfix t z (.inr hz) }⟩
  have E : (K a).curry 1 = (K b).curry 1 := by
    apply ContinuousMap.ext
    intro z
    change S (a (R (z,1)).1) (delay 1 (R (z,1)).2) =
      S (b (R (z,1)).1) (delay 1 (R (z,1)).2)
    rcases hR (z,1) with h|h
    · rw [h, show delay 1 0 = 1 by apply Subtype.ext; simp [delay],s1,s1]
      exact congrArg (cylinderTarget g) (pr _)
    · rw [eq _ h]
  exact (deform a).trans (E.symm ▸ (deform b).symm)
end

private lemma nullDisk {A : Set X} {x : A} {d : Chart n} (hd : good d)
    (a : relativeCube n A x) (b : C(D n,X)) (hb : ∀ p, b p ∈ A)
    (H : (forget d a).HomotopicRel b (rim n)) :
    cls a = constantClass n A x := by
  obtain ⟨H⟩ := H
  have start (p : Box n) : forget d a (d p) = a.val p := by
    change a.val (d.symm (d p)) = _
    rw [d.symm_apply_apply]
  let F : C(Box n,X) := b.comp ⟨d,d.continuous⟩
  have fixed (t : I) (p : Box n) (h : p ∈ J n ∨ p ∈ T n) :
      H (t,d p) = a.val p := (H.eq_fst t ((hd p).mpr h)).trans (start p)
  have fj (p : Box n) (hp : p ∈ J n) : F p = x.val :=
    (H.apply_one (d p)).symm.trans ((fixed 1 p (.inl hp)).trans (a.property.1 p hp))
  have first : a.val.HomotopicWith F (admissible n A x) := by
    refine ⟨{ toFun := fun p => H (p.1,d p.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (d.continuous.comp continuous_snd))
              map_zero_left := fun p => (H.apply_zero _).trans (start p)
              map_one_left := fun p => H.apply_one _
              prop' := ?_ }⟩
    intro t
    refine ⟨fun p hp => (fixed t p (.inl hp)).trans (a.property.1 p hp),?_⟩
    intro p hp
    change H (t,d p) ∈ A
    rw [fixed t p (.inr hp)]
    exact a.property.2 hp
  apply Quotient.sound
  change a.val.HomotopicWith (ContinuousMap.const _ x.val) (admissible n A x)
  apply first.trans
  refine ⟨{ toFun := fun p => F (p.2.1,p.2.2 * σ p.1)
            continuous_toFun := by fun_prop
            map_zero_left := by intro p; simp
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro p
    rw [unitInterval.symm_one,mul_zero]
    exact fj _ (.inr rfl)
  intro t
  refine ⟨?_,fun _ _ => hb _⟩
  intro p hp
  apply fj
  exact hp.imp_right (fun h => by change p.2 = 0 at h; simp [h])

private lemma vertex [CWStructure Z] (z : Z) :
    ∃ w : Z, w ∈ skeleton Z 0 ∧ Joined z w := by
  let o : Disk 0 := ⟨0,by simp⟩
  obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton 0 0 le_rfl (ContinuousMap.const _ z) (by
    intro s
    have h := s.property
    rw [Subsingleton.elim s.val 0] at h
    simp [Sphere] at h)
  exact ⟨g o,hg ⟨_,rfl⟩,⟨{ toFun := fun t => H (t,o),
                            continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const),
                            source' := H.apply_zero _,
                            target' := H.apply_one _ }⟩⟩

private lemma liftClass
    (i : Z → X) (hi : IsEmbedding i) (j : Z → Y) (hj : IsEmbedding j)
    (k : C(X,Y)) (hk : HPi.Spec.weakEquivalence k) (eq : ∀ z, k (i z) = j z)
    (A : Set Y) (sub : range j ⊆ A) (z : Z)
    (a : relativeCube n A ⟨j z,sub ⟨_,rfl⟩⟩) (ha : ∀ w, a.val (w,1) ∈ range j) :
    ∃ c : relativePi n (range i) ⟨i z,z,rfl⟩,
      induced (A := range i) (B := A) n k (show MapsTo k (range i) A from by
        rintro _ ⟨x,rfl⟩; exact sub ⟨x,(eq x).symm⟩)
        (x := ⟨i z,z,rfl⟩) (y := ⟨j z,sub ⟨_,rfl⟩⟩) (eq z) c = cls a := by
  have h : MapsTo k (range i) (range j) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,(eq x).symm⟩
  let e := hi.toHomeomorph.symm.trans hj.toHomeomorph
  have ee : HRelWeak.Spec.restriction k h = (⟨e,e.continuous⟩ : C(range i,range j)) := by
    apply ContinuousMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change k (i x) = j (hi.toHomeomorph.symm (hi.toHomeomorph x))
    rw [Homeomorph.symm_apply_apply,eq]
  have weak : HPi.Spec.weakEquivalence (HRelWeak.Spec.restriction k h) := by
    rw [ee]
    apply HWeakLaws.ofHomotopyInverse
    refine ⟨⟨e.symm,e.symm.continuous⟩,?_,?_⟩
    · rw [show (⟨e.symm,e.symm.continuous⟩ : C(range j,range i)).comp
        ⟨e,e.continuous⟩ = ContinuousMap.id _ from ContinuousMap.ext e.symm_apply_apply]
    · rw [show (⟨e,e.continuous⟩ : C(range i,range j)).comp
        ⟨e.symm,e.symm.continuous⟩ = ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply]
  let b : relativeCube n (range j) ⟨j z,z,rfl⟩ :=
    ⟨a.val,a.property.1,by rintro ⟨w,t⟩ (ht : t = 1); subst t; exact ha w⟩
  obtain ⟨c,hc⟩ := (HRelWeak.comparison k h hk weak ⟨i z,z,rfl⟩
    ⟨j z,z,rfl⟩ (eq z) n).2 (cls b)
  refine ⟨c,?_⟩
  induction c using Quotient.inductionOn with
  | h r =>
    exact congrArg (induced (A := range j) (B := A) n (ContinuousMap.id Y) (show MapsTo (ContinuousMap.id Y) (range j) A from
      fun _ h => sub h) (x := ⟨j z,z,rfl⟩) (y := ⟨j z,sub ⟨_,rfl⟩⟩) rfl) hc

private lemma improve [CWStructure Z] [CWStructure Y] [CompactlyGeneratedSpace X]
    (f : C(Z,X)) (g : C(Y,X)) (i : C(Z,Y)) (hi : IsEmbedding i) (ext : g.comp i = f)
    (sk : ∀ m : ℕ, m ≤ n → skeleton Y m ⊆ i '' skeleton Z m)
    (old : relativeConnected n (range (cylinderIn f)))
    (d : Chart n) (hd : good d)
    (fill : ∀ j : Index f n, ∃ (b : relativeCube n (range (cylinderIn f))
      (Spec.base f j.1.val)) (l : C(D n,Y)), cls b = j.2 ∧
      (∀ p ∈ rim n, ∃ z, forget d b p = cylinderIn f z ∧ l p = i z) ∧
      ∀ p, g (l p) = cylinderProj f (forget d b p)) :
    relativeConnected (n+1) (range (cylinderIn g)) := by
  let := C1_6.cwGenerated Z
  let := C1_6.cwGenerated Y
  obtain ⟨k,hk,ke,kt,kp⟩ := compareCyl f g i ext
  have maps : MapsTo k (range (cylinderIn f)) (range (cylinderIn g)) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨i z,(ke z).symm⟩
  have kill (z : Z) (hz : z ∈ skeleton Z 0)
      (c : relativePi n (range (cylinderIn f)) (Spec.base f z)) :
      induced n k maps (x := Spec.base f z) (y := Spec.base g (i z)) (ke z) c =
      constantClass n _ _ := by
    obtain ⟨b,l,hb,hl,pl⟩ := fill ⟨⟨z,hz⟩,c⟩
    change cls b = c at hb
    rw [← hb]
    let a : relativeCube n (range (cylinderIn g)) (Spec.base g (i z)) :=
      ⟨k.comp b.val,admissible_comp k maps (ke z) b.property⟩
    let L : C(D n,cylinder g) := ⟨fun p => cylinderIn g (l p),
      (embedding g).continuous.comp l.continuous⟩
    apply nullDisk hd a L (fun p => ⟨l p,rfl⟩)
    apply sameProjection g
    · intro p hp
      obtain ⟨w,hw,hw'⟩ := hl p hp
      change k (forget d b p) = cylinderIn g (l p)
      rw [hw,hw',ke]
    · intro p
      exact (kp (forget d b p)).trans (pl p).symm
  constructor
  · intro p
    obtain ⟨S,s0,s1,-⟩ := slide g
    obtain ⟨⟨_,z,rfl⟩,h⟩ := old.1 (cylinderTarget f (cylinderProj g p))
    refine ⟨Spec.base g (i z),Joined.trans (y := cylinderTarget g (cylinderProj g p)) ?_ ?_⟩
    · exact ⟨{ toFun := S p, continuous_toFun := (S p).continuous,
               source' := s0 p, target' := s1 p }⟩
    · change Joined _ (cylinderIn g (i z))
      rw [← ke]
      rw [← kt]
      exact h.map k.continuous
  intro m hm
  rintro ⟨_,y,rfl⟩
  obtain ⟨w,hw,⟨p⟩⟩ := vertex y
  obtain ⟨z,hz,rfl⟩ := sk 0 (Nat.zero_le _) hw
  obtain ⟨E,-⟩ := (C1_3.existence.2 _ (range (cylinderIn g))
    (Spec.base g y) (Spec.base g (i z)) (p.map (embedding g).toHomeomorph.continuous) m).1
  suffices h : ∀ c : relativePi m (range (cylinderIn g)) (Spec.base g (i z)),
      c = constantClass m _ _ from
    ⟨fun a b => E.injective ((h (E a)).trans (h (E b)).symm)⟩
  intro c
  induction c using Quotient.inductionOn with
  | h a =>
    obtain ⟨b,hb,top⟩ := normalize (cylinderIn g) (embedding g) (i z) hw n (by omega) a
    let j := cylinderIn g ∘ i
    have sub : range j ⊆ range (cylinderIn g) := by
      rintro _ ⟨v,rfl⟩; exact ⟨i v,rfl⟩
    have htop (w) : b.val (w,1) ∈ range j := by
      obtain ⟨v,hv,e⟩ := top w
      obtain ⟨u,_,rfl⟩ := sk n le_rfl hv
      exact ⟨u,e⟩
    obtain ⟨r,hr⟩ := liftClass _ (embedding f) j ((embedding g).comp hi) k hk ke
      _ sub z b htop
    change cls a = _
    refine hb.symm.trans (hr.symm.trans ?_)
    change induced m k maps (x := Spec.base f z) (y := Spec.base g (i z)) (ke z) r = _
    rcases (show m < n ∨ m = n by omega) with lt|rfl
    · have eq := (old.2 m lt (Spec.base f z)).elim r (constantClass m _ _)
      rw [eq]
      apply congrArg (fun b : relativeCube m (range (cylinderIn g)) (Spec.base g (i z)) => cls b)
      apply Subtype.ext
      exact ContinuousMap.ext (fun _ => ke z)
    · exact kill z hz r

private lemma representative [CWStructure Z] [CompactlyGeneratedSpace X]
    (f : C(Z,X)) (d : Chart n) (hd : good d) (j : Index f n) :
    ∃ (b : relativeCube n (range (cylinderIn f)) (Spec.base f j.1.val))
      (a : C(Sphere (n+1),Z)), cls b = j.2 ∧ range a ⊆ skeletonLT Z (n+1) ∧
        ∀ s, cylinderIn f (a s) = forget d b (boundaryInclusion (n+1) s) := by
  let := C1_6.cwGenerated Z
  obtain ⟨r,hr⟩ := Quotient.exists_rep j.2
  obtain ⟨b,hb,top⟩ := normalize (cylinderIn f) (embedding f) j.1.val j.1.property n le_rfl r
  have side (s : Sphere (n+1)) :
      forget d b (boundaryInclusion (n+1) s) ∈ cylinderIn f '' skeleton Z n := by
    let p := boundaryInclusion (n+1) s
    have hp := (hd (d.symm p)).mp (by rw [d.apply_symm_apply]; exact s.property)
    change b.val (d.symm p) ∈ _
    rcases hp with h|h
    · rw [b.property.1 _ h]
      have hz := j.1.property
      simp only [skeleton,mem_iUnion] at hz
      obtain ⟨m,hm,c,hc⟩ := hz
      refine ⟨j.1.val,?_,rfl⟩
      simp only [skeleton,mem_iUnion]
      exact ⟨m,by omega,c,hc⟩
    · have e : d.symm p = ((d.symm p).1,1) := Prod.ext rfl h
      rw [e]
      exact top _
  choose a ha eq using side
  have ca : Continuous a := (embedding f).continuous_iff.mpr (by
    rw [show cylinderIn f ∘ a = (forget d b) ∘ diskBoundary (n+1) from funext eq]
    exact (forget d b).continuous.comp (diskBoundary _).continuous)
  refine ⟨b,⟨a,ca⟩,hb.trans hr,?_,eq⟩
  rw [← P202.Topology.skeletonIndexing]
  rintro _ ⟨s,rfl⟩
  exact ha s

private lemma extend {J : Type u} (a : J → C(Sphere (n+1),Z))
    (f : C(Z,X)) (F : J → C(D n,X))
    (h : ∀ j s, f (a j s) = F j (boundaryInclusion (n+1) s)) :
    ∃ g : C(Attached (fun _ : J => n+1) a,X),
      g.comp (inclusion (fun _ : J => n+1) a) = f ∧
      ∀ j p, g (cell (fun _ : J => diskBoundary (n+1)) a j p) = F j p := by
  let L : Z ⊕ (Σ _ : J, D n) → X := Sum.elim f (fun z => F z.1 z.2)
  have cL : Continuous L := continuous_sum_dom.mpr
    ⟨f.continuous,continuous_sigma_iff.mpr (fun j => (F j).continuous)⟩
  let g : C(Attached (fun _ : J => n+1) a,X) :=
    ⟨Quot.lift L (by
      intro x y e
      cases e with
      | boundary j s => exact h j s),continuous_quot_lift _ cL⟩
  exact ⟨g,rfl,fun _ _ => rfl⟩

private lemma oldSkeleton {Z : TopCat.{u}} [CWStructure Z] {J : Type u}
    (a : J → C(Sphere (n+1),Z))
    (W : KTheoryFoundations.PlusCellModelSpec.AttachmentCW (X := Z) (n+1) a) :
    letI := W.cw
    ∀ m : ℕ, m ≤ n →
      skeleton (Attached (fun _ : J => n+1) a) m ⊆
        inclusion (fun _ : J => n+1) a '' skeleton Z m := by
  let := W.cw
  intro m hm y hy
  simp only [skeleton,mem_iUnion,openCell,mem_range] at hy
  obtain ⟨k,hk,c,p,rfl⟩ := hy
  cases e : W.labels k c with
  | inr j => have := j.property; omega
  | inl z =>
    refine ⟨interiorMap Z k z p,?_,?_⟩
    · simp only [skeleton,mem_iUnion]
      exact ⟨k,hk,z,p,rfl⟩
    · exact congrArg (fun l : C(Disk k,Attached (fun _ : J => n+1) a) =>
        l (interiorInclusion k p)) (W.old_chart k c z e).symm

theorem step : Spec.step.{u} := by
  intro Z _ X _ _ f n old
  let := C1_6.cwGenerated Z
  obtain ⟨d,hd⟩ := HMarkedDisk.charts n
  choose b a hb ha eq using representative f d hd
  obtain ⟨W,hW⟩ := HCWGlue.attach Z (Index f n) (n+1) a ha
  let := W.cw
  let F (j : Index f n) : C(D n,X) := ⟨_,(proj f).comp (forget d (b j)).continuous⟩
  obtain ⟨g,ext,hg⟩ := extend a f F (fun j s => congrArg (cylinderProj f) (eq j s))
  refine ⟨d,hd,b,a,W,g,fun j => ⟨hb j,ha j,eq j,hg j⟩,hW,ext,?_⟩
  apply improve f g _ W.oldEmbedding.isEmbedding ext (oldSkeleton a W) old d hd
  intro j
  refine ⟨b j,cell (fun _ : Index f n => diskBoundary (n+1)) a j,hb j,?_,hg j⟩
  intro p hp
  let s : Sphere (n+1) := ⟨p.val,hp⟩
  exact ⟨a j s,(eq j s).symm,(Quot.sound (Relation.boundary
    (i := fun _ : Index f n => diskBoundary (n+1)) (a := a) j s)).symm⟩

end JointTopology.Homotopy.HCWStep
