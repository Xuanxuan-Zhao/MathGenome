import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFiberWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1

noncomputable section
universe u
namespace JointTopology.Homotopy.HFiberWeak
open HCG HReplacements HPrism.Spec P202Specs.Topology P202.Topology
open scoped unitInterval
open Spec (Fiber)

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [Generated E] [Generated B] (p : C(E,B)) (b : B)

def incl : C(Fiber p b, hofib p b) :=
  ⟨fun x => forgetK.symm ⟨constantPath p (forgetK x).val, (forgetK x).property⟩,
   continuous_toK (Continuous.subtype_mk ((continuous_constantPath p).comp
     (continuous_subtype_val.comp continuous_forgetK)) _)⟩

def src : C(hofib p b,E) :=
  ⟨_, (continuous_pathSource p).comp (continuous_subtype_val.comp continuous_forgetK)⟩

def omega : C(hofib p b,C(I,B)) :=
  ⟨fun z => forgetK (forgetK (forgetK z).val).val.2,
   continuous_forgetK.comp (continuous_subtype_val.comp
     (continuous_forgetK.comp (continuous_subtype_val.comp continuous_forgetK))).snd⟩

omit [Generated E] [Generated B] in
theorem hext {z w : hofib p b} (h : src p b z = src p b w)
    (e : ∀ s, omega p b z s = omega p b w s) : z = w :=
  forgetK.injective (Subtype.ext (forgetK.injective (Subtype.ext
    (Prod.ext h (forgetK.injective (ContinuousMap.ext e))))))


set_option maxHeartbeats 800000
theorem deform (hp : C1_5.IsSerreFibration p) {n : ℕ} (a : C(UnitCube n,hofib p b))
    (ha : ∀ x ∈ CubeBoundary n, ∃ y, a x = incl p b y) :
    ∃ g : C(UnitCube n,Fiber p b),
      (∀ x ∈ CubeBoundary n, ∀ y, a x = incl p b y → g x = y) ∧
      Nonempty (a.HomotopyRel ((incl p b).comp g) (CubeBoundary n)) := by
  let z := (src p b).comp a
  let w := (omega p b).comp a
  let h : C(Prism n,B) := ⟨fun q => w q.1 q.2, by fun_prop⟩
  let d : C(↥(faces n),E) :=
    ⟨fun q => z q.val.1, z.continuous.comp continuous_subtype_val.fst⟩
  have start (x) : p (z x) = w x 0 := (forgetK (forgetK (a x)).val).property.symm
  have stop (x) : w x 1 = b := (forgetK (a x)).property
  have compat (q : faces n) : p (d q) = h q.val := by
    change p (z q.val.1) = w q.val.1 q.val.2
    rcases q.property with e | e
    · rw [e, start]
    obtain ⟨y,hy⟩ := ha _ e
    change p (src p b (a q.val.1)) = omega p b (a q.val.1) q.val.2
    rw [hy]
    rfl
  obtain ⟨L,fixL,proj⟩ := HPrism.relativeDiskLift p hp n h d compat
  let := HCGMaps.raiseProbes.{0,u} (UnitCube n)
  let := HCGMaps.raiseProbes.{0,u} (Prism n)
  have last (x) : p (L (x,1)) = b := (proj (x,1)).trans (stop x)
  let g : C(UnitCube n,Fiber p b) :=
    ⟨fun x => forgetK.symm ⟨L (x,1), last x⟩, HCGMaps.liftContinuous
      (Continuous.subtype_mk (L.continuous.comp (continuous_id.prodMk continuous_const)) _)⟩
  have fixed (x) (hx : x ∈ CubeBoundary n) (t : I) : L (x,t) = z x :=
    fixL ⟨(x,t), Or.inr hx⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy
    exact forgetK.injective (Subtype.ext ((fixed x hx 1).trans (congrArg (src p b) hy)))
  let R : Prism n → pathSpace B := fun q =>
    forgetK.symm ⟨fun s => w q.1 (max q.2 s), by fun_prop⟩
  have cr : Continuous R := by
    apply (HCGMaps.paths R).2
    change Continuous fun q : Prism n × I => w q.1.1 (max q.1.2 q.2)
    fun_prop
  have r0 (q : Prism n) : forgetK (R q) 0 = p (L q) := by
    change w q.1 (max q.2 0) = _
    rw [max_eq_left (show (0 : I) ≤ q.2 from bot_le)]
    exact (proj q).symm
  let M : C(Prism n,mappingPath p) :=
    ⟨fun q => forgetK.symm ⟨(L q,R q), r0 q⟩,
      HCGMaps.liftContinuous (Continuous.subtype_mk (L.continuous.prodMk cr) _)⟩
  have r1 (q : Prism n) : pathProj p (M q) = b := by
    change w q.1 (max q.2 1) = _
    rw [max_eq_right (show q.2 ≤ (1 : I) from le_top)]
    exact stop _
  let D : C(Prism n,hofib p b) :=
    ⟨fun q => forgetK.symm ⟨M q,r1 q⟩,
      HCGMaps.liftContinuous (Continuous.subtype_mk M.continuous _)⟩
  refine ⟨{ toFun := fun q => D (q.2,q.1)
            continuous_toFun := D.continuous.comp continuous_swap
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    refine hext p b (fixL ⟨(x,0), Or.inl rfl⟩) ?_
    intro s
    change w x (max 0 s) = w x s
    rw [max_eq_right (show (0 : I) ≤ s from bot_le)]
  · intro x
    refine hext p b rfl ?_
    intro s
    change w x (max 1 s) = p (L (x,1))
    rw [max_eq_left (show s ≤ (1 : I) from le_top), last, stop]
  · intro t x hx
    refine hext p b (fixed x hx t) ?_
    intro s
    obtain ⟨y,hy⟩ := ha x hx
    change omega p b (a x) (max t s) = omega p b (a x) s
    rw [hy]
    rfl

theorem reflectRel (hp : C1_5.IsSerreFibration p) {n : ℕ}
    (a c : C(UnitCube n,Fiber p b))
    (H : ((incl p b).comp a).HomotopyRel ((incl p b).comp c) (CubeBoundary n)) :
    Nonempty (a.HomotopyRel c (CubeBoundary n)) := by
  let split : C(UnitCube (n+1), I × UnitCube n) :=
    ⟨fun x => (x 0, fun i => x i.succ), by fun_prop⟩
  let join : C(I × UnitCube n, UnitCube (n+1)) :=
    ⟨fun q => Fin.cons q.1 q.2, Continuous.finCons (A := fun _ => I)
      continuous_fst continuous_snd⟩
  let A : C(UnitCube (n+1),hofib p b) := ⟨_, H.continuous.comp split.continuous⟩
  have eq (t : I) (x : UnitCube n) : A (join (t,x)) = H (t,x) := by
    change H (Fin.cons (α := fun _ => I) t x 0, fun i : Fin n => Fin.cons (α := fun _ => I) t x i.succ) = _
    simp
  have sides (x) (hx : x ∈ CubeBoundary (n+1)) : ∃ y, A x = incl p b y := by
    change ∃ y, H (x 0, fun i : Fin n => x i.succ) = incl p b y
    obtain ⟨i,hi⟩ := hx
    cases i using Fin.cases with
    | zero =>
      rcases hi with h | h
      · rw [h]
        exact ⟨_, H.map_zero_left _⟩
      · rw [h]
        exact ⟨_, H.map_one_left _⟩
    | succ i => exact ⟨_, H.eq_fst _ ⟨i,hi⟩⟩
  obtain ⟨g,hg,_⟩ := deform p b hp A sides
  refine ⟨{ toFun := fun q => g (join q)
            continuous_toFun := g.continuous.comp join.continuous
            map_zero_left := fun x => hg _ ⟨0,Or.inl (by simp [join])⟩ _
              ((eq 0 x).trans (H.map_zero_left x))
            map_one_left := fun x => hg _ ⟨0,Or.inr (by simp [join])⟩ _
              ((eq 1 x).trans (H.map_one_left x))
            prop' := ?_ }⟩
  intro t x hx
  refine hg (join (t,x)) ?_ _ ((eq t x).trans (H.eq_fst t hx))
  obtain ⟨i,hi⟩ := hx
  exact ⟨i.succ, by simpa [join] using hi⟩

theorem weak : Spec.weakType.{u} := by
  intro E B _ _ _ _ p hp b
  refine ⟨incl p b, fun _ => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro a c
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective c
    intro h
    have hj : Joined (incl p b x) (incl p b y) := Quotient.exact h
    obtain ⟨P⟩ := hj
    obtain ⟨G⟩ := reflectRel p b hp (n := 0) (ContinuousMap.const _ x)
      (ContinuousMap.const _ y)
      { toFun := fun q => P q.1
        continuous_toFun := P.continuous.comp continuous_fst
        map_zero_left := fun _ => P.source
        map_one_left := fun _ => P.target
        prop' := fun _ _ ⟨i,_⟩ => Fin.elim0 i }
    exact ZerothHomotopy.sound (G.toHomotopy.evalAt 0)
  · intro a
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨g,_,⟨G⟩⟩ := deform p b hp (n := 0) (ContinuousMap.const _ x)
      (fun _ ⟨i,_⟩ => Fin.elim0 i)
    exact ⟨ZerothHomotopy.mk (g 0), (ZerothHomotopy.sound (G.toHomotopy.evalAt 0)).symm⟩
  · intro n x
    let f : PointedMap _ _ x (incl p b x) := ⟨incl p b,rfl⟩
    constructor
    · intro a c
      obtain ⟨a,rfl⟩ := cubeClass_surjective a
      obtain ⟨c,rfl⟩ := cubeClass_surjective c
      intro h
      obtain ⟨H⟩ := (higherClassEquality _ _ _ (cubeMap f a) (cubeMap f c)).mp h
      exact (higherClassEquality _ _ _ a c).mpr (reflectRel p b hp a.val c.val H)
    · intro a
      obtain ⟨a,rfl⟩ := cubeClass_surjective a
      obtain ⟨g,hg,G⟩ := deform p b hp a.val (fun t ht => ⟨x,a.property t ht⟩)
      let c : CubeMap (n+1) x := ⟨g, fun t ht => hg t ht x (a.property t ht)⟩
      exact ⟨cubeClass c, ((higherClassEquality _ _ _ a (cubeMap f c)).mpr G).symm⟩

end JointTopology.Homotopy.HFiberWeak
