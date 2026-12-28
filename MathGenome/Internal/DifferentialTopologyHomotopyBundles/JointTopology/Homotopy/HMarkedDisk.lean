import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology Topology
namespace JointTopology.Homotopy.HMarkedDisk
open Spec HRel.Spec C1_2.Spec

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Set X} {x : A}

private def joinCube (n : ℕ) : Box n ≃ₜ UnitCube (n+1) where
  toFun := snoc
  invFun z := (fun i => z i.castSucc, z (Fin.last n))
  left_inv z := by ext <;> simp [snoc]
  right_inv z := Fin.snoc_init_self z
  continuous_toFun := C1_2.snocContinuous
  continuous_invFun := by fun_prop

private theorem joined (p : Box n) :
    joinCube n p ∈ CubeBoundary (n+1) ↔ p ∈ J n ∨ p ∈ T n := by
  refine ⟨?_, C1_2.snocBoundary p⟩
  rintro ⟨i,hi⟩
  change snoc p i = 0 ∨ snoc p i = 1 at hi
  induction i using Fin.lastCases with
  | last =>
    simp only [snoc, Fin.snoc_last] at hi
    exact hi.imp_left Or.inr
  | cast i => exact Or.inl (Or.inl ⟨i, by simpa only [snoc, Fin.snoc_castSucc] using hi⟩)

theorem charts : Spec.charts := by
  intro n
  obtain ⟨d,h⟩ := HCubeSphere.disk (n+1)
  exact ⟨(joinCube n).trans d, fun p => (h _).trans (joined p)⟩

private theorem forget_apply (d : Chart n) (a : relativeCube n A x) (z : Box n) :
    forget d a (d z) = a.val z := congrArg a.val (d.symm_apply_apply z)

theorem naturality : Spec.naturality.{u,v} := by
  intro n d X Y _ _ A B x y k h e a
  exact ⟨⟨_, admissible_comp k h e a.property⟩, rfl, rfl⟩

theorem restriction : Spec.restriction.{u} := by
  intro m d _
  obtain ⟨e,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented m
  refine ⟨_,q,hq,hb,hf,?_⟩
  intro X _ A x a
  obtain ⟨F,hF,hs,_⟩ := HCubeSphere.descent m _ q hq hb hf A x
  obtain ⟨g,hg⟩ := hs (topFace a)
  have eq := hF g
  rw [hg] at eq
  refine ⟨g, ?_, ?_, eq, rfl⟩
  · intro z hz
    rw [forget_apply, g.point]
    exact a.property.1 z hz
  · intro z
    rw [forget_apply]
    exact congrArg Subtype.val (DFunLike.congr_fun eq z)

private theorem retract {Y : Type} [TopologicalSpace Y] {m : ℕ}
    (e : Y ≃ₜ UnitCube m) (S : Set Y) (he : ∀ z, e z ∈ CubeBoundary m ↔ z ∈ S) :
    ∃ R : C(Y × I,Y × I),
      (∀ p, (R p).2 = 0 ∨ (R p).1 ∈ S) ∧
      ∀ p, p.2 = 0 ∨ p.1 ∈ S → R p = p := by
  obtain ⟨r,hr⟩ := HPrism.prismRetraction m
  let E := e.prodCongr (Homeomorph.refl I)
  have iff (p : Y × I) : E p ∈ HPrism.Spec.faces m ↔ p.2 = 0 ∨ p.1 ∈ S :=
    or_congr Iff.rfl (he p.1)
  refine ⟨⟨fun p => E.symm (r (E p)).val,
    E.symm.continuous.comp (r.continuous.comp E.continuous).subtype_val⟩, ?_, ?_⟩
  · intro p
    apply (iff _).mp
    change E (E.symm (r (E p)).val) ∈ _
    rw [E.apply_symm_apply]
    exact (r (E p)).property
  · intro p hp
    exact (congrArg (fun z => E.symm z.val) (hr ⟨E p,(iff p).mpr hp⟩)).trans
      (E.symm_apply_apply p)

private def delay (t s : I) : I :=
  ⟨max 0 ((t : ℝ) - s), le_max_left _ _,
    max_le zero_le_one ((sub_le_self _ s.property.1).trans t.property.2)⟩

private theorem delay_self (t : I) : delay t t = 0 := by
  apply Subtype.ext
  simp [delay]

theorem compression : Spec.compression.{u} := by
  rintro n X _ A f ⟨g,hg,⟨H⟩⟩
  obtain ⟨e,he⟩ := HCubeSphere.disk (n+1)
  obtain ⟨R,hR,fix⟩ := retract e.symm (rim n) (fun z => by
    change _ ↔ z.val ∈ P202.Cellular.Sphere (n+1)
    simpa using (he (e.symm z)).symm)
  let K : C(I × D n,X) := ⟨fun p =>
    H (delay p.1 (R p.swap).2, (R p.swap).1), by
      apply H.continuous.comp
      unfold delay
      fun_prop⟩
  have kfix (t : I) (z : D n) (hz : t = 0 ∨ z ∈ rim n) : K (t,z) = f z := by
    change H (delay t (R (z,t)).2, (R (z,t)).1) = _
    rw [fix (z,t) hz]
    exact (congrArg (fun s => H (s,z)) (delay_self t)).trans (H.apply_zero z)
  refine ⟨K.curry 1, ?_, ⟨{
    toFun := K
    continuous_toFun := K.continuous
    map_zero_left := fun z => kfix 0 z (.inl rfl)
    map_one_left := fun _ => rfl
    prop' := fun t z hz => kfix t z (.inr hz) }⟩⟩
  rintro _ ⟨z,rfl⟩
  change H (delay 1 (R (z,1)).2, (R (z,1)).1) ∈ A
  rcases hR (z,1) with h|h
  · rw [h, show delay 1 0 = 1 by apply Subtype.ext; simp [delay], H.apply_one]
    exact hg ⟨_,rfl⟩
  · exact H.prop _ h

private def low (t : I) : I :=
  ⟨max 0 (1 - 2 * (t : ℝ)), le_max_left _ _,
    max_le zero_le_one (sub_le_self _ (mul_nonneg (by norm_num) t.property.1))⟩
private def wide (t : I) := σ (low (σ t))

private theorem phases (t : I) : low t = 0 ∨ wide t = 1 := by
  by_cases h : 1 ≤ 2 * (t : ℝ)
  · left
    exact Subtype.ext (max_eq_left (by linarith : 1 - 2 * (t : ℝ) ≤ 0))
  · right
    apply unitInterval.symm_eq_one.mpr
    apply Subtype.ext
    exact max_eq_left (by change 1 - 2 * (1 - (t : ℝ)) ≤ 0; linarith)

private def move (w : UnitCube n) (y t : I) : Box n :=
  (fun i => w i * wide t, y * low t)

@[simp] private theorem start (w : UnitCube n) (y : I) : move w y 0 = (w,y) := by
  have h : low 0 = 1 := by apply Subtype.ext; simp [low]
  have k : low 1 = 0 := by apply Subtype.ext; norm_num [low]
  simp [move, wide, h, k]

@[simp] private theorem finish (w : UnitCube n) (y : I) : move w y 1 = 0 := by
  have h : low 0 = 1 := by apply Subtype.ext; simp [low]
  have k : low 1 = 0 := by apply Subtype.ext; norm_num [low]
  ext <;> simp [move, wide, h, k]

private theorem move_side {w : UnitCube n} (hw : w ∈ CubeBoundary n) (y t : I) :
    move w y t ∈ J n := by
  rcases phases t with h|h
  · exact Or.inr (show y * low t = 0 by rw [h,mul_zero])
  · left
    change (fun i => w i * wide t) ∈ CubeBoundary n
    simpa [h] using hw

private abbrev bd (n : ℕ) := J n ∪ T n

/-- First extend the motion of the sides over the top using r, then
extend the resulting boundary homotopy over the whole box using R. -/
private theorem collapse (n : ℕ) :
    ∃ L : C(Box n × I,Box n),
      (∀ z, L (z,0) = z) ∧ (∀ t, L (0,t) = 0) ∧
      (∀ t z, z ∈ J n → L (z,t) ∈ J n) ∧
      (∀ t z, z ∈ bd n → L (z,t) ∈ bd n) ∧
      ∀ z ∈ J n, L (z,1) = 0 := by
  obtain ⟨R,_,fix⟩ := retract (joinCube n) (bd n) joined
  obtain ⟨r,hr,fr⟩ := retract (Homeomorph.refl (UnitCube n)) (CubeBoundary n)
    (fun _ => Iff.rfl)
  let F : C(Box n × I,Box n) := ⟨fun p =>
    move (r (p.1.1,p.2)).1 p.1.2 (max (r (p.1.1,p.2)).2 (p.2 * σ p.1.2)), by
      unfold move wide low
      fun_prop⟩
  have side (z : UnitCube n) (hz : z ∈ CubeBoundary n) (y t : I) :
      F ((z,y),t) = move z y t := by
    change move (r (z,t)).1 y (max (r (z,t)).2 (t * σ y)) = _
    rw [fr (z,t) (.inr hz)]
    exact congrArg (move z y) (max_eq_left unitInterval.mul_le_left)
  have keeps (t : I) (p : Box n) (hp : p ∈ J n) : F (p,t) ∈ J n := by
    rcases p with ⟨z,y⟩
    rcases hp with h|h
    · rw [side z h]
      exact move_side h y t
    · change y = 0 at h
      subst y
      right
      simp [F,move]
  refine ⟨F.comp R, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z,y⟩
    rw [ContinuousMap.comp_apply, fix _ (.inl rfl)]
    simp [F, fr (z,0) (.inl rfl)]
  · intro t
    rw [ContinuousMap.comp_apply, fix _ (.inr (.inl (.inr rfl)))]
    cases n with
    | zero =>
      apply Prod.ext (Subsingleton.elim _ _)
      simp [F,move]
    | succ m =>
      change F (((0 : UnitCube (m+1)),0),t) = 0
      rw [side _ ⟨0,.inl rfl⟩]
      ext <;> simp [move]
  · intro t p hp
    rw [ContinuousMap.comp_apply, fix _ (.inr (.inl hp))]
    exact keeps t p hp
  · intro t p hp
    rw [ContinuousMap.comp_apply, fix _ (.inr hp)]
    rcases hp with h|h
    · exact .inl (keeps t p h)
    rcases p with ⟨z,y⟩
    change y = 1 at h
    subst y
    have E : F ((z,1),t) = move (r (z,t)).1 1 (r (z,t)).2 := by
      simp [F]
    rw [E]
    rcases hr (z,t) with a|a
    · rw [a,start]
      exact .inr rfl
    · exact .inl (move_side a _ _)
  · intro p hp
    rw [ContinuousMap.comp_apply, fix _ (.inr (.inl hp))]
    rcases p with ⟨z,y⟩
    rcases hp with h|h
    · rw [side z h,finish]
    · change y = 0 at h
      subst y
      simp [F]
      rw [max_eq_right (show (r (z,1)).2 ≤ 1 from (r (z,1)).2.property.2), finish]

private theorem forget_marked {d : Chart n} (hd : good d)
    {f : C(Box n,X)} (hf : admissible n A x f) :
    marked d A x (forget d ⟨f,hf⟩) := by
  constructor
  · rw [forget_apply]
    exact hf.1 0 (.inr rfl)
  · intro z hz
    obtain ⟨p,rfl⟩ := d.surjective z
    rw [forget_apply]
    rcases (hd p).mp hz with h|h
    · exact (hf.1 p h).symm ▸ x.property
    · exact hf.2 h

theorem comparison : Spec.comparison.{u} := by
  intro n d hd X _ A x
  obtain ⟨L,h0,hx,hJ,hB,h1⟩ := collapse n
  let N (f : C(D n,X)) : C(Box n,X) :=
    ⟨fun z => f (d (L (z,1))), by fun_prop⟩
  have norm (f : C(D n,X)) (hf : marked d A x f) : admissible n A x (N f) := by
    constructor
    · intro z hz
      change f (d (L (z,1))) = _
      rw [h1 z hz]
      exact hf.1
    · intro z hz
      exact hf.2 ((hd _).mpr (hB 1 z (.inr hz)))
  have adjust (a : relativeCube n A x) :
      ContinuousMap.HomotopicWith a.val (N (forget d a)) (admissible n A x) := by
    refine ⟨{
      toFun := fun p => a.val (L (p.2,p.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => congrArg a.val (h0 z)
      map_one_left := fun z => (forget_apply d a (L (z,1))).symm
      prop' := ?_ }⟩
    intro t
    refine ⟨fun z hz => a.property.1 _ (hJ t z hz), ?_⟩
    intro z hz
    change a.val (L (z,t)) ∈ A
    rcases hB t z (.inr hz) with h|h
    · rw [a.property.1 _ h]
      exact x.property
    · exact a.property.2 h
  refine ⟨fun a => forget_marked hd a.property, ?_, ?_⟩
  · intro f hf
    refine ⟨⟨_,norm f hf⟩, ⟨{
      toFun := fun p => f (d (L (d.symm p.2,p.1)))
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := fun z => rfl
      prop' := ?_ }⟩⟩
    · intro z
      simp only [h0,d.apply_symm_apply]
    · intro t
      constructor
      · change f (d (L (d.symm (d 0),t))) = _
        rw [d.symm_apply_apply,hx]
        exact hf.1
      · intro z hz
        have hb : d.symm z ∈ bd n := (hd _).mp (by rwa [d.apply_symm_apply])
        exact hf.2 ((hd _).mpr (hB t _ hb))
  · intro a b
    constructor
    · intro h
      obtain ⟨H⟩ : ContinuousMap.HomotopicWith a.val b.val (admissible n A x) :=
        Quotient.exact h
      exact ⟨{
        toFun := fun p => H (p.1,d.symm p.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk
          (d.symm.continuous.comp continuous_snd))
        map_zero_left := fun z => H.apply_zero _
        map_one_left := fun z => H.apply_one _
        prop' := fun t => forget_marked hd (H.prop t) }⟩
    · rintro ⟨H⟩
      apply Quotient.sound
      exact (adjust a).trans (ContinuousMap.HomotopicWith.trans ⟨{
        toFun := fun p => H (p.1,d (L (p.2,1)))
        continuous_toFun := by apply H.continuous.comp; fun_prop
        map_zero_left := fun z => H.apply_zero _
        map_one_left := fun z => H.apply_one _
        prop' := fun t => norm _ (H.prop t) }⟩ (adjust b).symm)

/-- Apply the collar correction to the original disk, including the
initial adjustment to a cubical representative. -/
theorem compressTrivial {d : Chart n} (hd : good d) {f : C(D n,X)}
    (a : relativeCube n A x)
    (ha : ContinuousMap.HomotopicWith f (forget d a) (marked d A x))
    (h : cls a = constantClass n A x) :
    ∃ g : C(D n,X), Set.range g ⊆ A ∧ ContinuousMap.HomotopicRel f g (rim n) := by
  let c : relativeCube n A x :=
    ⟨ContinuousMap.const _ x.val,fun _ _ => rfl,fun _ _ => x.property⟩
  obtain ⟨H⟩ := ha.trans (((comparison n d hd X A x).2.2 a c).mp h)
  apply compression n X A f
  refine ⟨forget d c, ?_, ⟨⟨H.toHomotopy,fun t => (H.prop t).2⟩⟩⟩
  rintro _ ⟨z,rfl⟩
  exact x.property

theorem compressDisk (f : C(D n,X)) (hf : Set.MapsTo f (rim n) A)
    (h : ∀ a : A, Subsingleton (relativePi n A a)) :
    ∃ g : C(D n,X), Set.range g ⊆ A ∧ ContinuousMap.HomotopicRel f g (rim n) := by
  obtain ⟨d,hd⟩ := charts n
  let a : A := ⟨f (d 0),hf ((hd 0).mpr (.inl (.inr rfl)))⟩
  obtain ⟨b,hb⟩ := (comparison n d hd X A a).2.1 f ⟨rfl,hf⟩
  exact compressTrivial hd b hb ((h a).allEq _ _)

end JointTopology.Homotopy.HMarkedDisk
