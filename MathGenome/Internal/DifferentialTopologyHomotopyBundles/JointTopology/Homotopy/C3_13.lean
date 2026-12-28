import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiffDisk
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open scoped unitInterval
open P202Specs.Topology P202.Topology P202.Topology.DiskCollar
namespace JointTopology.Homotopy.C3_13
open Spec HDiffDisk.Spec
open private sameClass from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiffDisk

lemma threads (A : ℕ → Type u) (p : ∀ j, A (j+1) → A j)
    (h : ∀ j, Nonempty (A j)) (r : ℕ) (hs : ∀ j ≥ r, Function.Surjective (p j)) :
    ∃ a : ∀ j, A j, ∀ j, p j (a (j+1)) = a j := by
  induction r generalizing A with
  | zero =>
    choose s he using fun j => hs j (Nat.zero_le j)
    exact ⟨Nat.rec (motive := A) (Classical.choice (h 0)) s, fun j => he j _⟩
  | succ r ih =>
    obtain ⟨b,hb⟩ := ih (fun i => A (i+1)) (fun i => p (i+1)) (fun i => h (i+1))
      (fun i hi => hs _ (Nat.succ_le_succ hi))
    refine ⟨fun j => Nat.casesOn (motive := A) j (p 0 (b 0)) b, ?_⟩
    rintro (_|j)
    · rfl
    · exact hb j

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma moveSurj {x : X} {y : Y} (p : PointedMap X Y x y)
    (hs : Function.Surjective (higherInduced n p)) {z : X} (d : Path x z) :
    Function.Surjective (higherInduced n (⟨p.map,rfl⟩ : PointedMap X Y z (p.map z))) := by
  rcases p with ⟨k,rfl⟩
  obtain ⟨E,hE,_⟩ := (C1_3.existence.1 X _ _ d n).1
  obtain ⟨F,hF,_⟩ := (C1_3.existence.1 Y _ _ (d.map k.continuous) n).1
  intro b
  obtain ⟨a,ha⟩ := hs (F.symm b)
  exact ⟨E a, ((C1_3.naturality X Y k n).1 _ _ _ E F hE hF a).trans
    ((congrArg F ha).trans (F.apply_symm_apply b))⟩

lemma correct (e : Frame (n+1)) (k : C(X,Y)) (g : C(ClosedDisk (n+1),X))
    (f : C(ClosedDisk (n+1),Y)) (h : Same f (k.comp g))
    (hs : Function.Surjective (higherInduced n
      (⟨k,rfl⟩ : PointedMap X Y (g (center _)) (k (g (center _)))))) :
    ∃ b, Same b g ∧ (k.comp b).HomotopicRel f (DiskBoundary _) := by
  obtain ⟨q,hq⟩ := hs (cubeClass (glued e f (k.comp g) h))
  obtain ⟨a,rfl⟩ := cubeClass_surjective q
  let b := put e g a
  have hb : Same b g := HDiffDisk.put_same e g a
  refine ⟨b,hb,(sameClass e _ _ (k.comp g) (fun z hz => congrArg k (hb z hz)) h).mp ?_⟩
  refine Eq.trans ?_ hq
  rw [← HDiffDisk.class_put e g a, higherInducedFormula]
  apply congrArg cubeClass
  ext z
  change (if _ then _ else _) = k (if _ then _ else _)
  split <;> rfl

variable [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]

lemma strict (k : C(X,Y)) (hk : C1_5.Spec.IsSerreFibration k)
    (g : C(UnitCube n,X)) (f : C(UnitCube n,Y))
    (H : (k.comp g).HomotopyRel f (CubeBoundary n)) :
    ∃ b : C(UnitCube n,X), (∀ z ∈ CubeBoundary n, b z = g z) ∧
      k.comp b = f ∧ g.HomotopicRel b (CubeBoundary n) := by
  obtain ⟨L,hL,hp⟩ := C1_6.relativeDiskLift k hk n
    ⟨_,H.continuous.comp continuous_swap⟩
    ⟨fun z => g z.val.1,g.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩ (by
      rintro ⟨⟨z,t⟩,ht⟩
      change k (g z) = H (t,z)
      rcases (show t = 0 ∨ z ∈ CubeBoundary n from ht) with rfl|hz
      · exact (H.apply_zero z).symm
      · exact (H.eq_fst t hz).symm)
  refine ⟨⟨fun z => L (z,1),L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun z hz => hL ⟨(z,1),Or.inr hz⟩, ?_, ⟨?_⟩⟩
  · ext z
    exact (hp (z,1)).trans (H.apply_one z)
  · exact {
      toFun := fun p => L (p.2,p.1)
      continuous_toFun := L.continuous.comp continuous_swap
      map_zero_left := fun z => hL ⟨(z,0),Or.inl rfl⟩
      map_one_left := fun _ => rfl
      prop' := fun t z hz => hL ⟨(z,t),Or.inr hz⟩ }

lemma fillStep {x : X} {y : Y} (p : PointedMap X Y x y)
    (hp : C1_5.Spec.IsSerreFibration p.map)
    (hs : Function.Surjective (higherInduced n p))
    (g : C(UnitCube (n+1),X)) (hg : g 0 = x)
    (f : C(UnitCube (n+1),Y))
    (h : ∀ z ∈ CubeBoundary (n+1), f z = p.map (g z)) :
    ∃ b : C(UnitCube (n+1),X), (∀ z ∈ CubeBoundary (n+1), b z = g z) ∧
      p.map.comp b = f := by
  obtain ⟨e⟩ := HDiffDisk.frames (n+1)
  let u : C(ClosedDisk (n+1),UnitCube (n+1)) := ⟨e.d.symm,e.d.symm.continuous⟩
  let v : C(UnitCube (n+1),ClosedDisk (n+1)) := ⟨e.d,e.d.continuous⟩
  have uv (z) : u (v z) = z := e.d.symm_apply_apply z
  have h0 : (g.comp u) (e.d 0) = x := (congrArg g (uv 0)).trans hg
  let d : Path x ((g.comp u) (center _)) :=
    ((inward (e.d 0)).map (g.comp u).continuous).cast h0.symm rfl
  obtain ⟨b,hb,⟨H⟩⟩ := correct e p.map (g.comp u) (f.comp u)
    (fun z hz => h _ ((e.bd (e.d.symm z)).mpr (by simpa using hz))) (moveSurj p hs d)
  have K : (p.map.comp (b.comp v)).HomotopyRel f (CubeBoundary (n+1)) := {
    toFun := fun w => H (w.1,v w.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (v.continuous.comp continuous_snd))
    map_zero_left := fun z => H.apply_zero _
    map_one_left := fun z => (H.apply_one _).trans (congrArg f (uv z))
    prop' := fun t z hz => H.eq_fst t ((e.bd z).mp hz) }
  obtain ⟨c,hc,he,_⟩ := strict p.map hp _ _ K
  exact ⟨c,fun z hz => (hc z hz).trans ((hb _ ((e.bd z).mp hz)).trans
    (congrArg g (uv z))),he⟩

variable (T : Tower.{u})

lemma serre (j : ℕ) : C1_5.Spec.IsSerreFibration (T.p j).map :=
  fun m => T.fib j (UnitCube m)

def assemble {Z : Type} [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    (g : ∀ j, C(Z,T.E j)) (h : ∀ j, (T.p j).map.comp (g (j+1)) = g j) :
    C(Z,T.Limit) := by
  letI := HCGMaps.raiseProbes.{0,u} Z
  let a : Z → T.Threads := fun z => ⟨fun j => g j z,fun j => DFunLike.congr_fun (h j) z⟩
  have ha : Continuous a := (continuous_pi fun j => (g j).continuous).subtype_mk _
  exact ⟨_,HCGMaps.liftContinuous ha⟩

lemma project_ext {a b : T.Limit} (h : ∀ j, (T.proj j).map a = (T.proj j).map b) : a = b :=
  HCG.forgetK.injective (Subtype.ext (funext h))

lemma fill (hs : T.stable n) (F : UnitCube (n+1) → T.Limit) (h0 : F 0 = T.base)
    (h : ∀ j, ∃ g : C(UnitCube (n+1),T.E j),
      ∀ z ∈ CubeBoundary (n+1), g z = (T.proj j).map (F z)) :
    ∃ b : C(UnitCube (n+1),T.Limit), ∀ z ∈ CubeBoundary (n+1), b z = F z := by
  let A := fun j => {g : C(UnitCube (n+1),T.E j) //
    ∀ z ∈ CubeBoundary (n+1), g z = (T.proj j).map (F z)}
  let p : ∀ j, A (j+1) → A j := fun j g =>
    ⟨(T.p j).map.comp g.val, fun z hz => (congrArg (T.p j).map (g.property z hz)).trans
      ((HCG.forgetK (F z)).property j)⟩
  obtain ⟨r,hr⟩ := hs
  have sur : ∀ j ≥ r, Function.Surjective (p j) := by
    intro j hj f
    obtain ⟨g,hg⟩ := h (j+1)
    have g0 : g 0 = T.x (j+1) := by
      rw [hg 0 ⟨0,Or.inl rfl⟩, h0]
      rfl
    obtain ⟨b,hb,he⟩ := fillStep _ (serre T j) (hr j hj) g g0 f.val (fun z hz =>
      (f.property z hz).trans (((HCG.forgetK (F z)).property j).symm.trans
        (congrArg (T.p j).map (hg z hz).symm)))
    exact ⟨⟨b,fun z hz => (hb z hz).trans (hg z hz)⟩,Subtype.ext he⟩
  obtain ⟨a,ha⟩ := threads A p (fun j => (h j).elim fun g hg => ⟨⟨g,hg⟩⟩) r sur
  exact ⟨assemble T (fun j => (a j).val) (fun j => congrArg Subtype.val (ha j)),
    fun z hz => project_ext T (fun j => (a j).property z hz)⟩

theorem connected : Spec.connected.{u} := by
  intro T hc hs
  have hb (x : T.Limit) : Joined T.base x := by
    let F := fun z : UnitCube 1 => if z 0 = 0 then T.base else x
    have h : ∀ j, ∃ g : C(UnitCube 1,T.E j),
        ∀ z ∈ CubeBoundary 1, g z = (T.proj j).map (F z) := by
      intro j
      let := hc j
      obtain ⟨d⟩ := PathConnectedSpace.joined (T.x j) ((T.proj j).map x)
      refine ⟨⟨fun z => d (z 0), d.continuous.comp (continuous_apply _)⟩, ?_⟩
      rintro z ⟨i,hi⟩
      rw [Subsingleton.elim i 0] at hi
      change d (z 0) = _
      rcases hi with h|h
      · simp only [F,h,ite_true,d.source]
        rfl
      · simp [F,h]
    obtain ⟨b,hb⟩ := fill T hs F (by simp [F]) h
    exact ⟨{
      toFun := fun t => b (fun _ => t)
      continuous_toFun := b.continuous.comp (continuous_pi fun _ => continuous_id)
      source' := (hb (fun _ => 0) ⟨0,Or.inl rfl⟩).trans (by simp [F])
      target' := (hb (fun _ => 1) ⟨0,Or.inr rfl⟩).trans (by simp [F]) }⟩
  exact ⟨⟨T.base⟩,fun x y => (hb x).symm.trans (hb y)⟩

def comparison (n : ℕ) : HigherPi (n+1) T.Limit T.base →* T.groups n where
  toFun a := ⟨fun j => higherInduced n (T.proj j) a, by
    intro j
    obtain ⟨g,rfl⟩ := cubeClass_surjective a
    change cubeClass (cubeMap (T.p j) (cubeMap (T.proj (j+1)) g)) =
      cubeClass (cubeMap (T.proj j) g)
    apply congrArg cubeClass
    ext z
    exact (HCG.forgetK (g.val z)).property j⟩
  map_one' := Subtype.ext (funext fun j => map_one (higherInduced n (T.proj j)))
  map_mul' a b := Subtype.ext (funext fun j => map_mul (higherInduced n (T.proj j)) a b)

lemma comparison_surjective (n : ℕ) : Function.Surjective (comparison T n) := by
  intro a
  let A := fun j => {g : CubeMap (n+1) (T.x j) // cubeClass g = a.val j}
  let p : ∀ j, A (j+1) → A j := fun j g => ⟨cubeMap (T.p j) g.val,
    (congrArg (higherInduced n (T.p j)) g.property).trans (a.property j)⟩
  have ne (j) : Nonempty (A j) := by
    obtain ⟨g,hg⟩ := cubeClass_surjective (a.val j)
    exact ⟨⟨g,hg⟩⟩
  have sur : ∀ j ≥ 0, Function.Surjective (p j) := by
    intro j _ f
    obtain ⟨g⟩ := ne (j+1)
    obtain ⟨H⟩ := (higherClassEquality _ _ _ (p j g).val f.val).mp
      ((p j g).property.trans f.property.symm)
    obtain ⟨b,hb,he,hH⟩ := strict _ (serre T j) g.val.val f.val.val H
    let c : CubeMap (n+1) (T.x (j+1)) :=
      ⟨b,fun z hz => (hb z hz).trans (GenLoop.boundary g.val z hz)⟩
    have hc := (higherClassEquality _ _ _ g.val c).mpr hH
    exact ⟨⟨c,hc.symm.trans g.property⟩,Subtype.ext (Subtype.ext he)⟩
  obtain ⟨b,hb⟩ := threads A p ne 0 sur
  let g : CubeMap (n+1) T.base :=
    ⟨assemble T (fun j => (b j).val.val) (fun j => congrArg (fun c : A j => c.val.val) (hb j)),
      fun z hz => project_ext T (fun j => GenLoop.boundary (b j).val z hz)⟩
  exact ⟨cubeClass g,Subtype.ext (funext fun j => (b j).property)⟩

lemma comparison_injective (hs : T.stable (n+1)) :
    Function.Injective (comparison T n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro q hq
  obtain ⟨a,rfl⟩ := cubeClass_surjective q
  let tail := fun z : UnitCube (n+2) => fun i : Fin (n+1) => z i.succ
  let F := fun z : UnitCube (n+2) => if z 0 = 1 then a.val (tail z) else T.base
  have hf : ∀ j, ∃ g : C(UnitCube (n+2),T.E j),
      ∀ z ∈ CubeBoundary (n+2), g z = (T.proj j).map (F z) := by
    intro j
    have h : cubeClass (cubeMap (T.proj j) a) =
        cubeClass (GenLoop.const : CubeMap (n+1) (T.x j)) :=
      congrArg (fun b : T.groups n => b.val j) hq
    obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp h.symm
    refine ⟨⟨fun z => H (z 0,tail z), H.continuous.comp
      ((continuous_apply _).prodMk (continuous_pi fun i => continuous_apply i.succ))⟩, ?_⟩
    rintro z ⟨i,hi⟩
    change H (z 0,tail z) = _
    by_cases ht : z 0 = 1
    · simp only [F,ht,ite_true]
      exact H.apply_one _
    simp [F,ht]
    cases i using Fin.cases with
    | zero =>
      rw [hi.resolve_right ht]
      exact H.apply_zero _
    | succ i =>
      exact H.eq_fst _ (show tail z ∈ CubeBoundary (n+1) from ⟨i,hi⟩)
  obtain ⟨b,hb⟩ := fill T hs F (by simp [F]) hf
  let c := fun (t : I) (z : UnitCube (n+1)) => Fin.cons (α := fun _ => I) t z
  have c0 (t z) : c t z 0 = t := by simp [c]
  have ct (t z) : tail (c t z) = z := by ext i; simp [tail,c]
  symm
  apply (higherClassEquality _ _ _ (GenLoop.const : CubeMap (n+1) T.base) a).mpr
  refine ⟨{
    toFun := fun p => b (c p.1 p.2)
    continuous_toFun := b.continuous.comp
      (continuous_fst.finCons (A := fun _ => I) continuous_snd)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    rw [hb _ ⟨0,Or.inl (c0 _ _)⟩]
    simp only [F,c0,zero_ne_one,ite_false]
    rfl
  · intro z
    rw [hb _ ⟨0,Or.inr (c0 _ _)⟩]
    simp only [F,c0,ct,ite_true]
  · intro t z hz
    have hc : c t z ∈ CubeBoundary (n+2) := by
      obtain ⟨i,hi⟩ := hz
      exact ⟨i.succ,by simpa [c] using hi⟩
    change b (c t z) = T.base
    rw [hb _ hc]
    simp only [F,ct]
    split
    · exact GenLoop.boundary a z hz
    · rfl

theorem iso : Spec.iso.{u} := by
  intro T n _ hs
  exact ⟨MulEquiv.ofBijective (comparison T n)
    ⟨comparison_injective T hs,comparison_surjective T n⟩,fun _ _ => rfl⟩

end JointTopology.Homotopy.C3_13
