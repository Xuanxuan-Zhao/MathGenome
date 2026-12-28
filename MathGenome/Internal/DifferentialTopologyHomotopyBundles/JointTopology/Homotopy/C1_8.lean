import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_8
open HRel.Spec C1_2.Spec C1_4.Spec HCG.Spec C1_5.Spec Spec HPrism.Spec
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)) (e : E)
  {n : ℕ}
abbrev RC (n : ℕ) := relativeCube n (F p e) (pt p e)
abbrev RP (n : ℕ) := relativePi n (F p e) (pt p e)

def project (f : RC p e n) : CubeMap (n+1) (p e) :=
  C1_4.assemble (p.comp f.val) (by
    rintro z (h|h)
    · exact congrArg p (f.property.1 z h)
    · exact f.property.2 h)

theorem evalProject (f : RC p e n) (z) :
    (project p e f).val (snoc z) = p (f.val z) :=
  congrArg (p.comp f.val) (C1_4.split_join z)

theorem projectEq (a : CubeMap (n+1) (p e)) (f : RC p e n)
    (h : ∀ z, p (f.val z) = a.val (snoc z)) : project p e f = a :=
  Subtype.ext (ContinuousMap.ext fun z =>
    (h _).trans (congrArg a.val (C1_4.join_split z)))

def push (n : ℕ) : RP p e n → HigherPi (n+1) B (p e) :=
  Quotient.lift (fun f => cubeClass (project p e f)) (by
    rintro a b ⟨H⟩
    change ContinuousMap.HomotopyWith a.val b.val (admissible n (F p e) (pt p e)) at H
    refine C1_4.deform (A := Set.univ) (x := ⟨p e,trivial⟩)
      ⟨fun z => p (H z), p.continuous.comp H.continuous⟩ ?_ _ _ ?_ ?_
    · rintro t z (hz|hz)
      · exact congrArg p ((H.prop t).1 _ hz)
      · exact (H.prop t).2 hz
    · exact fun z => (congrArg p (H.apply_zero z)).trans (evalProject p e a z).symm
    · exact fun z => (congrArg p (H.apply_one z)).trans (evalProject p e b z).symm)

theorem pushFormula (a : CubeMap (n+1) (p e)) (f : RC p e n)
    (h : ∀ z, p (f.val z) = a.val (snoc z)) : push p e n (cls f) = cubeClass a :=
  congrArg cubeClass (projectEq p e a f h)

theorem pushMul (G : Group (RP p e (n+1))) (hG : laws G) :
    letI := G
    ∀ a b, push p e (n+1) (a*b) = push p e (n+1) a * push p e (n+1) b := by
  intro a b
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  obtain ⟨c,hc,he⟩ := hG 0 a b
  change push p e _ (cls a * cls b) = cubeClass (project p e a) * cubeClass (project p e b)
  rw [← he, ← (C1_1.operations.1 (n+1) B (p e)).1 (Fin.castSucc (0 : Fin (n+1)))]
  apply pushFormula
  rintro ⟨z,t⟩
  have H := C1_2.restrictProduct (x := (⟨p e,trivial⟩ : (Set.univ : Set B)))
    0 (project p e a) (project p e b) z t
  refine Eq.trans ?_ H.symm
  rw [hc]
  split_ifs <;> exact (evalProject p e _ _).symm

variable [Generated E] [Generated B] (hp : IsSerreFibration p)
include hp

theorem liftCube (a : CubeMap (n+1) (p e)) :
    ∃ f : RC p e n, ∀ z, p (f.val z) = a.val (snoc z) := by
  obtain ⟨g,hg,hp'⟩ := HPrism.relativeDiskLift p hp n
    (a.val.comp ⟨snoc,C1_2.snocContinuous⟩) (ContinuousMap.const _ e)
    (fun z => (a.property _ (C1_2.snocBoundary z.val (Or.inl z.property.symm))).symm)
  exact ⟨⟨g,fun z hz => hg ⟨z,hz.symm⟩, fun z hz =>
    (hp' z).trans (a.property _ (C1_2.snocBoundary z (Or.inr hz)))⟩, hp'⟩

omit hp
-- Put homotopy time last among the horizontal variables.
def unpack (w : Prism (n+1)) : I × Prism n :=
  ((C1_4.splitCube w.1).2, (C1_4.splitCube w.1).1, w.2)

theorem unpack_snoc (t : I) (z : Prism n) :
    unpack (snoc (z.1,t),z.2) = (t,z) := by
  simp only [unpack,C1_4.split_join]

theorem casesFaces (w : faces (n+1)) :
    (unpack w.val).2 ∈ J n ∨ (unpack w.val).1 = 0 ∨ (unpack w.val).1 = 1 := by
  rcases w.property with h | h
  · exact Or.inl (Or.inr h)
  rcases C1_4.split_boundary w.val.1 h with (h|h)|h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

include hp in
theorem pushInj : Function.Injective (push p e n) := by
  intro a b
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  intro h
  obtain ⟨H⟩ := (C1_1.representatives.2 _ _ _ (project p e a) (project p e b)).mp h
  let U : C(Prism (n+1), I × Prism n) :=
    ⟨unpack, (C1_4.split_continuous.comp continuous_fst).snd.prodMk
      ((C1_4.split_continuous.comp continuous_fst).fst.prodMk continuous_snd)⟩
  let D : I × Prism n → E := fun w =>
    if (w.1 : ℝ) ≤ 1/2 then a.val w.2 else b.val w.2
  have fixed (t : I) (z : Prism n) (hz : z ∈ J n) : D (t,z) = e := by
    unfold D
    split_ifs
    · exact a.property.1 z hz
    · exact b.property.1 z hz
  have left (z) : D (0,z) = a.val z := by norm_num [D]
  have right (z) : D (1,z) = b.val z := by norm_num [D]
  let g : C(↥(faces (n+1)),E) := ⟨fun w => D (U w.val), by
    unfold D
    apply Continuous.if_le
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    intro w hw
    rcases casesFaces w with hj|ht|ht
    · exact (a.property.1 _ hj).trans (b.property.1 _ hj).symm
    · change (U w.val).1 = 0 at ht
      rw [ht] at hw
      norm_num at hw
    · change (U w.val).1 = 1 at ht
      rw [ht] at hw
      norm_num at hw⟩
  let K : C(I × Prism n,B) := ⟨fun w => H (w.1,snoc w.2),
    H.continuous.comp (continuous_fst.prodMk (C1_2.snocContinuous.comp continuous_snd))⟩
  have bd (t : I) (z) (hz : z ∈ J n ∨ z ∈ T n) : K (t,z) = p e :=
    (H.prop t _ (C1_2.snocBoundary z hz)).trans ((project p e a).property _ (C1_2.snocBoundary z hz))
  have compat (w : faces (n+1)) : p (g w) = (K.comp U) w.val := by
    change p (D ((U w.val).1,(U w.val).2)) = K ((U w.val).1,(U w.val).2)
    rcases casesFaces w with hj|ht|ht
    · change (U w.val).2 ∈ J n at hj
      rw [fixed _ _ hj,bd _ _ (Or.inl hj)]
    · change (U w.val).1 = 0 at ht
      rw [ht,left]
      exact ((H.apply_zero _).trans (evalProject p e a _)).symm
    · change (U w.val).1 = 1 at ht
      rw [ht,right]
      exact ((H.apply_one _).trans (evalProject p e b _)).symm
  obtain ⟨L,hL,pr⟩ := HPrism.relativeDiskLift p hp _ _ _ compat
  have onFace (t : I) (z : Prism n) (hz : z ∈ J n ∨ t = 0 ∨ t = 1) :
      L (snoc (z.1,t),z.2) = D (t,z) := by
    have mem : (snoc (z.1,t),z.2) ∈ faces (n+1) := by
      rcases hz with (h|h)|h|h
      · exact Or.inr (C1_2.snocBoundary _ (Or.inl (Or.inl h)))
      · exact Or.inl h
      · exact Or.inr (C1_2.snocBoundary _ (Or.inl (Or.inr h)))
      · exact Or.inr (C1_2.snocBoundary _ (Or.inr h))
    exact (hL ⟨_,mem⟩).trans (congrArg D (unpack_snoc t z))
  apply Quotient.sound
  refine ⟨{
    toFun := fun w => L (snoc (w.2.1,w.1),w.2.2)
    continuous_toFun := L.continuous.comp ((C1_2.snocContinuous.comp
      (continuous_snd.fst.prodMk continuous_fst)).prodMk continuous_snd.snd)
    map_zero_left := fun z => (onFace 0 z (Or.inr (Or.inl rfl))).trans (left z)
    map_one_left := fun z => (onFace 1 z (Or.inr (Or.inr rfl))).trans (right z)
    prop' := fun t => ⟨fun z hz => (onFace t z (Or.inl hz)).trans (fixed t z hz),
      fun z hz => (pr _).trans ((congrArg K (unpack_snoc t z)).trans (bd t z (Or.inr hz)))⟩ }⟩

include hp in
def comparison : Comparison p e := fun n =>
  Equiv.ofBijective (push p e n) ⟨pushInj p e hp, by
    intro a
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨f,hf⟩ := liftCube p e hp a
    exact ⟨cls f,pushFormula p e a f hf⟩⟩

include hp in
theorem components (a : PathComponents E) :
    a ∈ Set.range (componentMap (incl (pt p e)).map) ↔
      componentMap p a = ZerothHomotopy.mk (p e) := by
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective b
    exact congrArg ZerothHomotopy.mk b.property
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
  intro h
  have j : Joined (p x) (p e) := Quotient.exact h
  obtain ⟨l⟩ := j
  let H : C(Prism 0,B) := ⟨fun z => l z.2,l.continuous.comp continuous_snd⟩
  have start (w : faces 0) : p x = H w.val := by
    rcases w.property with hw|⟨i,_⟩
    · change p x = l w.val.2
      rw [hw,l.source]
    · exact Fin.elim0 i
  obtain ⟨L,hL,pr⟩ := HPrism.relativeDiskLift p hp 0 H (ContinuousMap.const _ x) start
  let y : F p e := ⟨L (0,1),(pr _).trans l.target⟩
  let c : Path x y.val := {
    toFun := fun t => L (0,t)
    continuous_toFun := L.continuous.comp (continuous_const.prodMk continuous_id)
    source' := hL ⟨_,Or.inl rfl⟩
    target' := rfl }
  exact ⟨ZerothHomotopy.mk y,(ZerothHomotopy.sound c).symm⟩

theorem sequence : Spec.sequence.{u} := by
  intro E B _ _ _ _ p hp e
  let L := comparison p e hp
  have hi (n) (a) : L n (C1_2.inc n (F p e) (pt p e) a) = higherInduced n (proj p e) a := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    exact pushFormula p e (cubeMap (proj p e) a) (C1_2.restrictCube (pt p e) a) (fun _ => rfl)
  have back (n) (a) : (L n).symm (higherInduced n (proj p e) a) =
      C1_2.inc n (F p e) (pt p e) a := (L n).symm_apply_eq.mpr (hi n a).symm
  have tail := HPairLow.tail E (F p e) (pt p e)
  have ex := C1_4.exactGroups E (F p e) (pt p e)
  refine ⟨L, ?_, fun _ => pushFormula p e, fun _ => rfl, fun _ => pushMul p e,
    ?_, ?_, ?_, ?_, ?_, ?_, components p e hp⟩
  · intro n a
    obtain ⟨f,hf⟩ := liftCube p e hp a
    exact ⟨f,hf,(L n).symm_apply_eq.mpr (pushFormula p e a f hf).symm⟩
  · intro n a b
    obtain ⟨G,hG,_,_,_,_,_,_,_,hb⟩ := C1_2.groups E (F p e) (pt p e) n
    let := G
    have hm : (L (n+1)).symm (a*b) = (L (n+1)).symm a * (L (n+1)).symm b := by
      apply (L (n+1)).injective
      have H : ∀ x y, L (n+1) (x*y) = L (n+1) x * L (n+1) y := pushMul p e G hG
      rw [H,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    unfold delta
    simp only [Function.comp_apply, hm, hb]
  · intro n a
    rw [← (ex n).1 a]
    exact Iff.of_eq (by rw [delta,Set.range_comp,Equiv.range_eq_univ,Set.image_univ])
  · intro n a
    rw [(ex n).2.1 _ C1_2.incFormula,← hi]
    exact (L n).injective.eq_iff.symm.trans (by rfl)
  · intro n a
    rw [delta,Function.comp_apply,← (ex n).2.2 _ C1_2.incFormula ((L (n+1)).symm a)]
    exact ⟨by rintro ⟨b,rfl⟩; exact ⟨b,(back _ _).symm⟩,
      by rintro ⟨b,hb⟩; exact ⟨b,(hi _ _).symm.trans ((L _).eq_symm_apply.mp hb)⟩⟩
  · intro a
    rw [lastMap,Function.comp_apply,← tail.1 _ C1_2.incFormula ((L 0).symm a)]
    exact ⟨by rintro ⟨b,rfl⟩; exact ⟨b,(back _ _).symm⟩,
      by rintro ⟨b,hb⟩; exact ⟨b,(hi _ _).symm.trans ((L _).eq_symm_apply.mp hb)⟩⟩
  · intro a
    refine Iff.trans ?_ (tail.2.1 a)
    exact Iff.of_eq (by rw [lastMap,Set.range_comp,Equiv.range_eq_univ,Set.image_univ])

omit [Generated E] [Generated B] in
theorem inverseFormula (L : Comparison p e) (hL : lifts p e L)
    (a : CubeMap (n+1) (p e)) (f : RC p e n)
    (h : ∀ z, p (f.val z) = a.val (snoc z)) :
    (L n).symm (cubeClass a) = cls f := by
  have idL : ∀ b, push p e n ((L n).symm b) = b := by
    intro b
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective b
    obtain ⟨g,hg,he⟩ := hL n b
    rw [he]
    exact pushFormula p e b g hg
  have eq := idL (L n (cls f))
  rw [Equiv.symm_apply_apply,pushFormula p e a f h] at eq
  exact (L n).symm_apply_eq.mpr eq

theorem natural : Spec.natural.{u,v} := by
  intro E B D C' _ _ _ _ p q e d L M hL hM k l square
  have maps : Set.MapsTo k.map (F p e) (F q d) := by
    intro x hx
    exact (square x).trans ((congrArg l.map hx).trans l.point)
  have base : k.map (pt p e) = (pt q d).val := k.point
  obtain ⟨r,hr,he,_,hb,_⟩ := C1_2.naturality E D _ _ _ _ k.map maps base
  obtain ⟨hi,hc⟩ := C1_4.naturalIncl E D _ _ _ _ k r hr
  have commute (n) (a) : (M n).symm (higherInduced n l a) =
      induced n k.map maps base ((L n).symm a) := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨f,hf,ha⟩ := hL n a
    rw [ha]
    exact inverseFormula q d M hM (cubeMap l a)
      ⟨k.map.comp f.val,admissible_comp k.map maps base f.property⟩
      (fun z => (square _).trans (congrArg l.map (hf z)))
  refine ⟨r,hr,hi,hc,?_,?_,?_,?_⟩
  · intro n a
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    change cubeClass (cubeMap (proj q d) (cubeMap k a)) =
      cubeClass (cubeMap l (cubeMap (proj p e) a))
    exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun z => square (a.val z)))
  · intro a
    obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective a
    exact congrArg ZerothHomotopy.mk (square a)
  · intro n a
    rw [delta,Function.comp_apply,commute]
    exact hb _ _
  · intro a
    rw [lastMap,Function.comp_apply,commute]
    exact he _

theorem fibrationLES : Spec.fibrationLES.{u,v} :=
  ⟨sequence, natural, HFiberWeak.weak, HCGMaps.weak⟩

end JointTopology.Homotopy.C1_8
