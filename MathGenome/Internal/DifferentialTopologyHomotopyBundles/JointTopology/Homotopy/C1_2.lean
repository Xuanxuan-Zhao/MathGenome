import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRel

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_2
open HRel.Spec HCG Spec

variable {X : Type u} [TopologicalSpace X] {A : Set X} {x : A} {n : ℕ}

def pathAt (a : relativeCube n A x) (z : UnitCube n) : P A x :=
  forgetK.symm ⟨⟨fun t => a.val (z,t),
    a.val.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    a.property.1 _ (Or.inr rfl), a.property.2 (show (z,1) ∈ T n from rfl)⟩

theorem path_ext {a b : P A x}
    (h : ∀ t, (forgetK a).val t = (forgetK b).val t) : a = b :=
  forgetK.injective (Subtype.ext (ContinuousMap.ext h))

theorem side (a : relativeCube n A x) (z) (hz : z ∈ CubeBoundary n) :
    pathAt a z = base A x :=
  path_ext fun t => a.property.1 (z,t) (Or.inl hz)

def curry (a : relativeCube n A x) : CubeMap n (base A x) :=
  ⟨⟨pathAt a, (HCGMaps.constrained _ _).mpr a.val.continuous⟩, side a⟩

theorem continuous_eval : Continuous fun p : P A x × I => (forgetK p.1).val p.2 :=
  (continuous_subtype_val.comp (HCGMaps.forgetContinuous.comp continuous_fst)).eval continuous_snd

def uncurry (b : CubeMap n (base A x)) : relativeCube n A x :=
  ⟨⟨fun p => (forgetK (b.val p.1)).val p.2,
    continuous_eval.comp ((b.val.continuous.comp continuous_fst).prodMk continuous_snd)⟩, by
    constructor
    · rintro ⟨z,t⟩ (hz|ht)
      · exact congrArg (fun p : P A x => (forgetK p).val t) (b.property z hz)
      · change t = 0 at ht
        subst t
        exact (forgetK (b.val z)).property.1
    · rintro ⟨z,t⟩ ht
      change t = 1 at ht
      subst t
      exact (forgetK (b.val z)).property.2⟩

def curryHom {a b : relativeCube n A x}
    (H : ContinuousMap.HomotopyWith a.val b.val (admissible n A x)) :
    CubeHomotopy (curry a) (curry b) where
  toFun p := pathAt ⟨_, H.prop p.1⟩ p.2
  continuous_toFun := (HCGMaps.constrained _ _).mpr
    (H.continuous.comp ((continuous_fst.fst).prodMk
      (continuous_fst.snd.prodMk continuous_snd)))
  map_zero_left z := path_ext fun t => H.apply_zero (z,t)
  map_one_left z := path_ext fun t => H.apply_one (z,t)
  prop' t z hz := (side ⟨_, H.prop t⟩ z hz).trans (side a z hz).symm

def uncurryHom {a b : CubeMap n (base A x)} (H : CubeHomotopy a b) :
    ContinuousMap.HomotopyWith (uncurry a).val (uncurry b).val (admissible n A x) where
  toFun p := (forgetK (H (p.1,p.2.1))).val p.2.2
  continuous_toFun := continuous_eval.comp
    ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  map_zero_left p := congrArg (fun q : P A x => (forgetK q).val p.2) (H.apply_zero p.1)
  map_one_left p := congrArg (fun q : P A x => (forgetK q).val p.2) (H.apply_one p.1)
  prop' t := (uncurry (n := n) (A := A) (x := x)
    ⟨H.toHomotopy.curry t, fun z hz => (H.prop t z hz).trans (a.property z hz)⟩).property

def adjunction (n : ℕ) (A : Set X) (x : A) :
    relativePi n A x ≃ HigherPi n (P A x) (base A x) where
  toFun := Quotient.lift (fun a => cubeClass (curry a)) (by
    rintro a b ⟨H⟩
    exact (C1_1.representatives.2 _ _ _ _ _).mpr ⟨curryHom H⟩)
  invFun q := Quotient.lift (fun b => cls (uncurry b)) (by
    rintro a b ⟨H⟩
    exact Quotient.sound (show ContinuousMap.HomotopicWith _ _ _ from ⟨uncurryHom H⟩)) q.unop
  left_inv q := Quotient.inductionOn q fun a => by
    change cls (uncurry (curry a)) = cls a
    rfl
  right_inv q := by
    obtain ⟨a, rfl⟩ := P202.Topology.cubeClass_surjective q
    change cubeClass (curry (uncurry a)) = cubeClass a
    rfl

def evaluation (A : Set X) (x : A) : PointedMap (P A x) A (base A x) x :=
  ⟨⟨fun p => ⟨(forgetK p).val 1, (forgetK p).property.2⟩,
    (continuous_eval.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩, rfl⟩

@[instance_reducible] def relativeGroup (n : ℕ) (A : Set X) (x : A) :
    Group (relativePi (n+1) A x) := (adjunction (n+1) A x).group

theorem groups : Spec.groups.{u} := by
  intro X _ A x n
  let G := relativeGroup n A x
  let E : relativePi (n+1) A x ≃* HigherPi (n+1) (P A x) (base A x) :=
    (adjunction (n+1) A x).mulEquiv
  have hb : ∀ a, boundary n a = higherInduced n (evaluation A x) (E a) :=
    fun a => Quotient.inductionOn a fun _ => rfl
  refine ⟨relativeGroup n A x, ?_, ?_, ?_, E, evaluation A x, fun _ => rfl,
    fun a => ⟨curry a, fun _ _ => rfl, rfl⟩, hb, ?_⟩
  · intro i a b
    refine ⟨uncurry (GenLoop.transAt i (curry a) (curry b)), ?_, ?_⟩
    · intro z t
      change (forgetK ((if _ then _ else _) : P A x)).val t = _
      split_ifs <;> rfl
    · apply E.injective
      rw [map_mul]
      exact (C1_1.operations.1 n _ _).1 i (curry a) (curry b)
  · apply E.injective
    rw [map_one]
    exact (C1_1.operations.1 n (P A x) (base A x)).2.1
  · intro hn a b
    apply E.injective
    rw [map_mul, map_mul]
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ m => exact C1_1.operations.2 m _ _ _ _
  · intro a b
    rw [hb, hb, hb, map_mul, map_mul]

def readPath (a : relativeCube 0 A x) : RelativePath A x :=
  ⟨(forgetK (pathAt a 0)).val, (forgetK (pathAt a 0)).property.1,
    (forgetK (pathAt a 0)).property.2⟩

theorem fromEnds {f : C(UnitCube 0 × I, X)}
    (h : ∀ z, f (z,0) = x.val ∧ f (z,1) ∈ A) : admissible 0 A x f := by
  constructor
  · rintro ⟨z,t⟩ (⟨i,_⟩|ht)
    · exact Fin.elim0 i
    · change t = 0 at ht
      subst t
      exact (h z).1
  · rintro ⟨z,t⟩ ht
    change t = 1 at ht
    subst t
    exact (h z).2

def writePath (p : RelativePath A x) : relativeCube 0 A x :=
  ⟨⟨fun z => p.map z.2, p.map.continuous.comp continuous_snd⟩,
    fromEnds fun _ => ⟨p.source,p.target_mem⟩⟩

def pathEquiv (A : Set X) (x : A) : relativePi 0 A x ≃ RelativePiOne A x where
  toFun := Quotient.map readPath (by
    rintro a b ⟨H⟩
    exact ⟨{
      toFun := fun p => H (p.1, 0, p.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      map_zero_left := fun t => H.apply_zero (0,t)
      map_one_left := fun t => H.apply_one (0,t)
      prop' := fun t => ⟨(H.prop t).1 (0,0) (Or.inr rfl),
        (H.prop t).2 (show (0,1) ∈ T 0 from rfl)⟩ }⟩)
  invFun := Quotient.map writePath (by
    rintro a b ⟨H⟩
    change ContinuousMap.HomotopyWith a.map b.map (fun f => f 0 = x.val ∧ f 1 ∈ A) at H
    exact ⟨{
      toFun := fun p => H (p.1,p.2.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
      map_zero_left := fun p => H.apply_zero p.2
      map_one_left := fun p => H.apply_one p.2
      prop' := fun t => fromEnds fun _ => H.prop t }⟩)
  left_inv q := Quotient.inductionOn q fun a => by
    change cls (writePath (readPath a)) = cls a
    apply congrArg cls
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact congrArg (fun z => a.val (z,p.2)) (Subsingleton.elim 0 p.1)
  right_inv q := Quotient.inductionOn q fun _ => rfl

theorem degreeOne : Spec.degreeOne.{u} := by
  intro X _ A x
  exact ⟨pathEquiv A x, rfl, fun a => ⟨readPath a, fun _ => rfl, rfl, rfl⟩⟩

theorem snocContinuous : Continuous (snoc (n := n)) :=
  Continuous.finSnoc (A := fun _ => I) continuous_fst continuous_snd

theorem snocBoundary (p : UnitCube n × I) (hp : p ∈ J n ∨ p ∈ T n) :
    snoc p ∈ CubeBoundary (n+1) := by
  rcases hp with ((⟨i,hi⟩|h)|h)
  · exact ⟨i.castSucc, by simpa only [snoc, Fin.snoc_castSucc] using hi⟩
  · exact ⟨Fin.last n, Or.inl ((Fin.snoc_last ..).trans h)⟩
  · exact ⟨Fin.last n, Or.inr ((Fin.snoc_last ..).trans h)⟩

theorem onBoundary {f : C(UnitCube (n+1), X)}
    (h : ∀ z ∈ CubeBoundary (n+1), f z = x.val) :
    admissible n A x (f.comp ⟨snoc, snocContinuous⟩) := by
  refine ⟨fun p hp => h _ (snocBoundary p (Or.inl hp)), ?_⟩
  intro p hp
  change f (snoc p) ∈ A
  rw [h _ (snocBoundary p (Or.inr hp))]
  exact x.property

def restrictCube (x : A) (a : CubeMap (n+1) x.val) : relativeCube n A x :=
  ⟨_, onBoundary (f := a.val) a.property⟩

def inc (n : ℕ) (A : Set X) (x : A) (a : HigherPi (n+1) X x.val) : relativePi n A x :=
  Quotient.map (restrictCube x) (by
    rintro a b ⟨H⟩
    exact ⟨{
      toFun := fun p => H (p.1, snoc p.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (snocContinuous.comp continuous_snd))
      map_zero_left := fun p => H.apply_zero _
      map_one_left := fun p => H.apply_one _
      prop' := fun t => onBoundary (f := H.toHomotopy.curry t)
        (fun z hz => (H.prop t z hz).trans (a.property z hz)) }⟩) a.unop

theorem incFormula : includes (inc n A x) :=
  fun a => ⟨restrictCube x a, fun _ => rfl, rfl⟩

theorem mulOfProduct {G : Group (relativePi (n+1) A x)} (h : laws G)
    {i : Fin (n+1)} {a b c : relativeCube (n+1) A x} (hc : product i a b c) :
    letI := G
    cls c = cls a * cls b := by
  obtain ⟨d, hd, he⟩ := h i a b
  have eq : c = d := Subtype.ext (ContinuousMap.ext fun p =>
    (hc p.1 p.2).trans (hd p.1 p.2).symm)
  exact (congrArg cls eq).trans he

theorem restrictProduct (i : Fin n) (a b : CubeMap (n+1) x.val) :
    product i (restrictCube x a) (restrictCube x b)
      (restrictCube x (GenLoop.transAt i.castSucc a b)) := by
  intro z t
  change (if ((snoc (z,t)) i.castSucc : ℝ) ≤ 1/2 then
    a.val (Function.update (snoc (z,t)) i.castSucc
      (Set.projIcc 0 1 zero_le_one (2 * snoc (z,t) i.castSucc)))
    else b.val (Function.update (snoc (z,t)) i.castSucc
      (Set.projIcc 0 1 zero_le_one (2 * snoc (z,t) i.castSucc - 1)))) = _
  simp only [snoc, Fin.snoc_castSucc, ← Fin.snoc_update]
  rfl

theorem inclusion : Spec.inclusion.{u} := by
  intro X _ A x
  refine ⟨⟨inc 0 A x, incFormula, rfl⟩, ?_⟩
  intro n G h
  have hm : ∀ a b, inc (n+1) A x (a * b) = inc (n+1) A x a * inc (n+1) A x b := by
    intro a b
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective b
    rw [← (C1_1.operations.1 (n+1) X x.val).1 (Fin.castSucc (0 : Fin (n+1))) a b]
    exact mulOfProduct h (restrictProduct 0 a b)
  exact ⟨MonoidHom.mk' (inc (n+1) A x) hm, incFormula⟩

theorem incUnique {j : HigherPi (n+1) X x.val → relativePi n A x} (h : includes j) :
    j = inc n A x := by
  funext a
  obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
  obtain ⟨b,hb,hj⟩ := h a
  exact hj.trans (congrArg cls (show b = restrictCube x a from
    Subtype.ext (ContinuousMap.ext hb)))

variable {Y : Type v} [TopologicalSpace Y] {B : Set Y} {y : B}

def post (k : C(X,Y)) (h : Set.MapsTo k A B) (e : k x = y)
    (a : relativeCube n A x) : relativeCube n B y :=
  ⟨k.comp a.val, admissible_comp k h e a.property⟩

theorem postProduct (k : C(X,Y)) (h : Set.MapsTo k A B) (e : k x = y)
    {i : Fin n} {a b c : relativeCube n A x} (hc : product i a b c) :
    product i (post k h e a) (post k h e b) (post k h e c) := by
  intro z t
  change k (c.val (z,t)) = _
  rw [hc z t]
  split_ifs <;> rfl

theorem naturality : Spec.naturality.{u,v} := by
  intro X Y _ _ A B x y k h e
  let r : PointedMap A B x y :=
    ⟨⟨fun a => ⟨k a, h a.property⟩,
      (k.continuous.comp continuous_subtype_val).subtype_mk _⟩, Subtype.ext e⟩
  refine ⟨r, fun _ => rfl, fun a => Quotient.inductionOn a fun _ => rfl,
    ?_, fun n a => Quotient.inductionOn a fun _ => rfl, ?_, ?_⟩
  · intro n
    let a : relativeCube n A x :=
      ⟨ContinuousMap.const _ x.val, fun _ _ => rfl, fun _ _ => x.property⟩
    let b : relativeCube n B y :=
      ⟨ContinuousMap.const _ y.val, fun _ _ => rfl, fun _ _ => y.property⟩
    exact congrArg cls (show post k h e a = b from
      Subtype.ext (ContinuousMap.ext fun _ => e))
  · intro n j l hj hl a
    rw [incUnique hj, incUnique hl]
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    rfl
  · intro n G D hg hd a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        obtain ⟨c, hc, eq⟩ := hg 0 a b
        change induced (n+1) k h e (cls a * cls b) = _
        rw [← eq]
        exact mulOfProduct hd (postProduct k h e hc)

end JointTopology.Homotopy.C1_2
