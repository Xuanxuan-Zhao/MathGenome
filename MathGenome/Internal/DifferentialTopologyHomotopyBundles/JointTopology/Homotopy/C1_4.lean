import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPairLow

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_4
open HRel.Spec C1_2.Spec Spec
variable {X : Type u} [TopologicalSpace X] {A : Set X} {x : A} {n : ℕ}

theorem atSubspace (a : HigherPi (n+1) A x) :
    a ∈ Set.range (boundary (x := x) n) ↔ higherInduced n (incl x) a = 1 := by
  constructor
  · rintro ⟨r,rfl⟩
    obtain ⟨f,rfl⟩ := Quotient.exists_rep r
    change cubeClass (cubeMap (incl x) (topFace f)) = cubeClass GenLoop.const
    symm
    apply (C1_1.representatives.2 _ _ _ _ _).mpr
    exact ⟨{
      toFun := fun p => f.val (p.2,p.1)
      continuous_toFun := f.val.continuous.comp continuous_swap
      map_zero_left := fun z => f.property.1 _ (Or.inr rfl)
      map_one_left := fun _ => rfl
      prop' := fun t z hz => f.property.1 _ (Or.inl hz) }⟩
  · obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    intro h
    obtain ⟨H⟩ := (C1_1.representatives.2 _ _ _ GenLoop.const (cubeMap (incl x) a)).mp h.symm
    let f : relativeCube (n+1) A x :=
      ⟨⟨fun p => H (p.2,p.1), H.continuous.comp continuous_swap⟩, by
        constructor
        · rintro ⟨z,s⟩ (hz|hs)
          · exact H.prop s z hz
          · change s = 0 at hs
            subst s
            exact H.apply_zero z
        · rintro ⟨z,s⟩ hs
          change s = 1 at hs
          subst s
          change H (1,z) ∈ A
          rw [H.apply_one]
          exact (a.val z).property⟩
    exact ⟨cls f, congrArg cubeClass (show topFace f = a from
      Subtype.ext (ContinuousMap.ext fun z => Subtype.ext (H.apply_one z)))⟩

def splitCube (z : UnitCube (n+1)) : UnitCube n × I :=
  (fun i => z i.castSucc, z (Fin.last n))

theorem split_continuous : Continuous (splitCube (n := n)) :=
  (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply _)

theorem split_boundary (z : UnitCube (n+1)) (hz : z ∈ CubeBoundary (n+1)) :
    splitCube z ∈ J n ∨ splitCube z ∈ T n := by
  obtain ⟨i,hi⟩ := hz
  induction i using Fin.lastCases with
  | last => exact hi.imp Or.inr id
  | cast i => exact Or.inl (Or.inl ⟨i,hi⟩)

theorem join_split (z : UnitCube (n+1)) : snoc (splitCube z) = z :=
  Fin.snoc_init_self z

theorem split_join (p : UnitCube n × I) : splitCube (snoc p) = p := by
  ext i <;> simp [splitCube,snoc]

def assemble {Y : Type u} [TopologicalSpace Y] {y : Y} (f : C(UnitCube n × I,Y))
    (h : ∀ p, p ∈ J n ∨ p ∈ T n → f p = y) : CubeMap (n+1) y :=
  ⟨f.comp ⟨splitCube,split_continuous⟩, fun z hz => h _ (split_boundary z hz)⟩

theorem fromSubspace (a : CubeMap (n+1) x) :
    C1_2.inc n A x (higherInduced n (incl x) (cubeClass a)) = constantClass n A x := by
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := fun p => (a.val (snoc (p.2.1,p.1*p.2.2))).val
    continuous_toFun := continuous_subtype_val.comp (a.val.continuous.comp
      (C1_2.snocContinuous.comp (continuous_snd.fst.prodMk
        (continuous_fst.mul continuous_snd.snd))))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro p
    rw [zero_mul]
    exact congrArg Subtype.val (a.property _ (C1_2.snocBoundary _ (Or.inl (Or.inr rfl))))
  · intro p
    rw [one_mul]
    rfl
  · intro t
    refine ⟨?_, fun p _ => (a.val (snoc (p.1,t*p.2))).property⟩
    rintro ⟨z,s⟩ (hz|hs)
    · exact congrArg Subtype.val (a.property _
        (C1_2.snocBoundary (z,t*s) (Or.inl (Or.inl hz))))
    · change s = 0 at hs
      subst s
      exact congrArg Subtype.val (a.property _
        (C1_2.snocBoundary (z,t*0) (Or.inl (Or.inr (mul_zero t)))))

theorem deform (f : C(I × UnitCube n × I,X))
    (h : ∀ t p, p ∈ J n ∨ p ∈ T n → f (t,p) = x.val)
    (a b : CubeMap (n+1) x.val)
    (ha : ∀ p, f (0,p) = a.val (snoc p))
    (hb : ∀ p, f (1,p) = b.val (snoc p)) :
    cubeClass a = cubeClass b := by
  apply (C1_1.representatives.2 _ _ _ _ _).mpr
  exact ⟨{
    toFun := fun p => f (p.1,splitCube p.2)
    continuous_toFun := f.continuous.comp (continuous_fst.prodMk
      (split_continuous.comp continuous_snd))
    map_zero_left := fun z => (ha _).trans (congrArg a.val (join_split z))
    map_one_left := fun z => (hb _).trans (congrArg b.val (join_split z))
    prop' := fun t z hz => (h t _ (split_boundary z hz)).trans (a.property z hz).symm }⟩

theorem toSubspace (a : CubeMap (n+1) x.val)
    (h : C1_2.inc n A x (cubeClass a) = constantClass n A x) :
    cubeClass a ∈ Set.range (higherInduced n (incl x)) := by
  obtain ⟨H⟩ := Quotient.exact h
  change ContinuousMap.HomotopyWith (C1_2.restrictCube x a).val
    (ContinuousMap.const _ x.val) (admissible n A x) at H
  have start (p : UnitCube n × I) : H (0,p) = a.val (snoc p) := H.apply_zero p
  have finish (p : UnitCube n × I) : H (1,p) = x.val := H.apply_one p
  have corner : ∀ z, H (0,z,1) = x.val := fun z =>
    (start _).trans (a.property _ (C1_2.snocBoundary _ (Or.inr rfl)))
  have side (t : I) (z) (hz : z ∈ CubeBoundary n) (s : I) : H (t,z,s) = x.val :=
    (H.prop t).1 _ (Or.inl hz)
  let g : C(UnitCube n × I,A) :=
    ⟨fun p => ⟨H (σ p.2,p.1,1),(H.prop _).2 (show (p.1,1) ∈ T n from rfl)⟩,
      by apply Continuous.subtype_mk; fun_prop⟩
  have hg : ∀ p, p ∈ J n ∨ p ∈ T n → g p = x := by
    rintro ⟨z,s⟩ hp
    apply Subtype.ext
    change H (σ s,z,1) = x.val
    rcases hp with ((hz|hs)|hs)
    · exact side _ _ hz _
    · change s = 0 at hs
      rw [hs,unitInterval.symm_zero,finish]
    · change s = 1 at hs
      rw [hs,unitInterval.symm_one,corner]
  -- Move the bottom edge to the diagonal. The left endpoint stays on the fixed face.
  let D : C(I × UnitCube n × I,X) :=
    ⟨fun p => H (p.1 * σ p.2.2,p.2), by fun_prop⟩
  have hd : ∀ t p, p ∈ J n ∨ p ∈ T n → D (t,p) = x.val := by
    rintro t ⟨z,s⟩ hp
    change H (t * σ s,z,s) = x.val
    rcases hp with ((hz|hs)|hs)
    · exact side _ _ hz _
    · exact (H.prop _).1 _ (Or.inr hs)
    · change s = 1 at hs
      rw [hs,unitInterval.symm_one,mul_zero,corner]
  let d := assemble (y := x.val) (D.comp ⟨fun p => (1,p),by fun_prop⟩) (hd 1)
  have diag (p) : D (1,p) = d.val (snoc p) :=
    congrArg (fun q => D (1,q)) (split_join p).symm
  have ad : cubeClass a = cubeClass d := by
    refine deform D hd a d ?_ diag
    intro p
    change H (0 * σ p.2,p) = _
    rw [zero_mul,start]
  refine ⟨cubeClass (assemble g hg), ?_⟩
  change cubeClass (cubeMap (incl x) (assemble g hg)) = _
  symm
  refine ad.trans ?_
  -- Slide the diagonal to height one. Its starting point now moves in the constant final cube.
  let E : C(I × UnitCube n × I,X) :=
    ⟨fun p => H (σ p.2.2,p.2.1,σ (σ p.2.2 * σ p.1)), by fun_prop⟩
  refine deform E ?_ d (cubeMap (incl x) (assemble g hg)) ?_ ?_
  · rintro t ⟨z,s⟩ hp
    change H (σ s,z,σ (σ s * σ t)) = x.val
    rcases hp with ((hz|hs)|hs)
    · exact side _ _ hz _
    · change s = 0 at hs
      rw [hs,unitInterval.symm_zero,finish]
    · change s = 1 at hs
      rw [hs,unitInterval.symm_one,zero_mul,unitInterval.symm_zero,corner]
  · intro p
    rw [← diag]
    change H (σ p.2,p.1,σ (σ p.2 * σ 0)) = H (1 * σ p.2,p)
    simp
  · intro p
    change H (σ p.2,p.1,σ (σ p.2 * σ 1)) = (g (splitCube (snoc p))).val
    rw [split_join,unitInterval.symm_one,mul_zero,unitInterval.symm_zero]
    rfl

private abbrev clip : ℝ → I := Set.projIcc 0 1 zero_le_one

theorem fillTop (f : relativeCube n A x)
    (H : CubeHomotopy (topFace f) GenLoop.const) :
    cls f ∈ Set.range (C1_2.inc n A x) := by
  have seam (z) : (H (0,z)).val = f.val (z,1) := congrArg Subtype.val (H.apply_zero z)
  let F : UnitCube n × ℝ → X := fun p =>
    if 1 ≤ p.2 then (H (clip (p.2-1),p.1)).val else f.val (p.1,clip p.2)
  have glue (z) : (H (clip (1-1),z)).val = f.val (z,clip 1) := by
    rw [sub_self,show clip 0 = 0 from Set.projIcc_left ..,
      show clip 1 = 1 from Set.projIcc_right ..,seam]
  have hc : Continuous F := by
    unfold F
    apply Continuous.if_le
    · unfold clip
      fun_prop
    · unfold clip
      fun_prop
    · fun_prop
    · fun_prop
    · intro p hp
      rw [← hp]
      exact glue _
  have left (z) (s : I) : F (z,s.val) = f.val (z,s) := by
    change (if 1 ≤ s.val then (H (clip (s.val-1),z)).val else f.val (z,clip s.val)) = _
    have hs : clip s.val = s := Set.projIcc_of_mem _ s.property
    split_ifs with h
    · have e := le_antisymm s.property.2 h
      rw [e,glue,← e,hs]
    · rw [hs]
  -- At time t the original cube occupies heights through 1/(1+t).
  -- The remaining collar traverses the top nullhomotopy up to time t.
  let L : C(I × UnitCube n × I,X) :=
    ⟨fun p => F (p.2.1,p.2.2.val * (1+p.1.val)),hc.comp (by fun_prop)⟩
  have top (t : I) (z) : L (t,z,1) = (H (t,z)).val := by
    change F (z,(1:ℝ)*(1+t.val)) = _
    rw [one_mul]
    have ht : 1 ≤ 1+t.val := le_add_of_nonneg_right t.property.1
    simp only [F,ht,ite_true,add_sub_cancel_left]
    rw [show clip t.val = t from Set.projIcc_of_mem _ t.property]
  have adm (t : I) : admissible n A x (L.comp ⟨fun p => (t,p),by fun_prop⟩) := by
    constructor
    · rintro ⟨z,s⟩ (hz|hs)
      · change F (z,s.val*(1+t.val)) = x.val
        unfold F
        split_ifs
        · exact congrArg Subtype.val ((H.prop _ z hz).trans ((topFace f).property z hz))
        · exact f.property.1 _ (Or.inl hz)
      · change s = 0 at hs
        subst s
        change F (z,(0:ℝ)*(1+t.val)) = x.val
        rw [zero_mul]
        refine (left z 0).trans ?_
        exact f.property.1 _ (Or.inr rfl)
    · rintro ⟨z,s⟩ hs
      change s = 1 at hs
      subst s
      change L (t,z,1) ∈ A
      rw [top]
      exact (H (t,z)).property
  let a := assemble (y := x.val) (L.comp ⟨fun p => (1,p),by fun_prop⟩) (by
    rintro ⟨z,s⟩ (h|h)
    · exact (adm 1).1 _ h
    · change s = 1 at h
      subst s
      change L (1,z,1) = x.val
      rw [top,H.apply_one]
      rfl)
  refine ⟨cubeClass a, ?_⟩
  symm
  apply Quotient.sound
  refine ⟨{
    toFun := L
    continuous_toFun := L.continuous
    map_zero_left := ?_
    map_one_left := fun p => congrArg (fun q => L (1,q)) (split_join p).symm
    prop' := adm }⟩
  intro p
  change F (p.1,p.2.val*(1+0)) = _
  rw [add_zero,mul_one,left]

theorem exactGroups : Spec.exactGroups.{u} := by
  intro X _ A x n
  refine ⟨atSubspace, ?_, ?_⟩
  · intro j hj a
    rw [C1_2.incUnique hj]
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective b
      exact fromSubspace b
    · obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective a
      exact toSubspace b
  · intro j hj a
    rw [C1_2.incUnique hj]
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective b
      change cubeClass (topFace (C1_2.restrictCube x b)) = cubeClass GenLoop.const
      apply congrArg cubeClass
      apply Subtype.ext
      apply ContinuousMap.ext
      intro z
      exact Subtype.ext (b.property _ (C1_2.snocBoundary (z,1) (Or.inr rfl)))
    · obtain ⟨f,rfl⟩ := Quotient.exists_rep a
      intro h
      obtain ⟨H⟩ := (C1_1.representatives.2 _ _ _ (topFace f) GenLoop.const).mp h
      exact fillTop f H

theorem naturalIncl : Spec.naturalIncl.{u,v} := by
  intro X Y _ _ A B x y k r hr
  constructor
  · intro n a
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    change cubeClass (cubeMap k (cubeMap (incl x) a)) =
      cubeClass (cubeMap (incl y) (cubeMap r a))
    exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun z => (hr (a.val z)).symm))
  · intro a
    obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective a
    exact congrArg ZerothHomotopy.mk (hr a).symm

theorem pairSequence : Spec.pairSequence.{u,v} :=
  ⟨C1_2.groups, C1_2.inclusion, exactGroups, HPairLow.tail, C1_2.naturality, naturalIncl⟩

end JointTopology.Homotopy.C1_4
