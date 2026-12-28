import Mathlib.Algebra.Group.TransferInstance
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConeCollapse

noncomputable section
open P202.Cellular Topology Set
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.Puppe
open HCG.Spec HReplacements.Spec HConeCollapse HCGMaps

variable {X Y W Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace Z] {x : X} {y : Y} {w : W} {z : Z}

theorem inclusion : Spec.inclusion.{u} := HConeCollapse.inclusion

lemma pre {a b : C(Y,Z)} (h : a.HomotopicRel b {y}) (f : basedMap x y) :
    (a.comp f.val).HomotopicRel (b.comp f.val) {x} := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy.compContinuousMap f.val,?_⟩⟩
  rintro t _ (rfl : _ = x)
  exact H.eq_fst t (show f.val _ ∈ ({y} : Set Y) from f.property)

abbrev compose (g : basedMap y w) (f : basedMap x y) : basedMap x w :=
  ⟨g.val.comp f.val, (congrArg g.val f.property).trans g.property⟩

def pull (f : basedMap x y) (z : Z) : basedClasses y z → basedClasses x z :=
  Quotient.lift (fun b => cls (compose b f)) (fun _ _ h => Quotient.sound (pre h f))

theorem classes : Spec.classes.{u} := by
  intro X Y W Z _ _ _ _ x y w f g z h
  refine ⟨pull f z,pull g z,fun _ => rfl,fun _ => rfl,rfl,rfl,?_⟩
  intro b
  induction b using Quotient.inductionOn with
  | _ b =>
    constructor
    · intro e
      obtain ⟨c,hc⟩ := (h z b).mp (Quotient.exact
        (show cls (compose b f) = cls (zeroMap x z) from e))
      exact ⟨cls c,Quotient.sound hc⟩
    rintro ⟨c,hc⟩
    induction c using Quotient.inductionOn with
    | _ c =>
      exact Quotient.sound ((h z b).mpr ⟨c,Quotient.exact
        (show cls (compose c g) = cls b from hc)⟩)

lemma first [CWStructure X] (f : basedMap x y) : Exact f (jMap f) := by
  intro Z _ z b
  constructor
  · rintro ⟨H⟩
    let G : C(X × I,Z) := ⟨_, H.continuous.comp continuous_swap⟩
    have top (a : X) : G (a,1) = z := H.apply_one a
    let l := coneMap x G (by
      intro a t h
      rw [top]
      rcases h with rfl|rfl
      · exact top _
      exact (H.eq_fst t (mem_singleton _)).trans
        ((congrArg b.val f.property).trans b.property))
    exact ⟨⟨glueMap f l b.val (fun a => H.apply_zero a),b.property⟩,
      ContinuousMap.HomotopicRel.refl _⟩
  rintro ⟨c,h⟩
  apply (pre h.symm f).trans
  let i : C(reducedCone x,mappingCone f) :=
    ⟨mappingConeCone f,continuous_quot_mk.comp continuous_inl⟩
  apply pathsRel ((c.val.comp (i.comp (coneParam x))).curry)
  · exact fun a => congrArg c.val (attached f a)
  · intro a
    exact (congrArg c.val ((congrArg (mappingConeCone f) (tip x a 1 (.inl rfl))).trans
      (basePt f))).trans c.property
  intro t
  apply congrArg c.val
  change mappingConeCone f (cp x x t) = mappingConeTarget f (f.val x)
  rw [tip x x t (.inr rfl),basePt,f.property]

lemma second [CWStructure X] [CWStructure Y] (f : basedMap x y)
    (hf : IsCellular f.val) (hx : x ∈ skeleton X 0) (v : C(mappingCone f,suspension x))
    (hv : Boundary f v) : Exact (jMap f) (⟨v,hv.2.1 _⟩ : basedMap (mappingConeTarget f y) (S x)) := by
  obtain ⟨p,d,q,m,hp,hd,_,hq,hm,⟨r,hr⟩,hs⟩ := iterated f hf hx
  obtain ⟨W,_,_⟩ := HCWCylinder.mapping f hf hx
  let j := jMap f
  let k := jMap j
  let a := mappingConeTarget f y
  let e := mappingConeTarget j a
  have he : q e = S x := (hq _).trans (hp.2.1 _)
  let Q : basedMap e (S x) := ⟨q,he⟩
  let R : basedMap (S x) e := ⟨r,by rw [← he]; exact hr.1⟩
  have P : q.comp k.val = p := ContinuousMap.ext hq
  have hqr := hr.2.2
  rw [he] at hqr
  have H : Exact j (⟨p,hp.2.1 _⟩ : basedMap a (S x)) := by
    intro Z _ z b
    rw [first j z b]
    constructor
    · rintro ⟨c,h⟩
      refine ⟨compose c R,?_⟩
      change ((c.val.comp r).comp p).HomotopicRel _ _
      rw [← P]
      exact (pre (hr.2.1.comp_continuousMap c.val) k).trans h
    rintro ⟨c,h⟩
    refine ⟨compose c Q,?_⟩
    change (c.val.comp (q.comp k.val)).HomotopicRel _ _
    rw [P]
    exact h
  have eq : v = p := ContinuousMap.ext (mapInd f
    (fun a t => (hv.2.2 a t).trans (hp.2.2 a t).symm)
    (fun b => (hv.2.1 b).trans (hp.2.1 b).symm))
  subst v
  exact @H

lemma rotate [CWStructure X] [CWStructure Y] (f : basedMap x y)
    (hf : IsCellular f.val) (hx : x ∈ skeleton X 0) :
    ∃ (p : basedMap (mappingConeTarget f y) (S x)) (m : basedMap (S x) (S y)),
      Boundary f p.val ∧ (∀ a t, m.val (sp x a t) = sp y (f.val a) (σ t)) ∧
      Exact (jMap f) p ∧ Exact p m := by
  obtain ⟨p,d,q,m,hp,hd,_,hq,hm,⟨r,hr⟩,hs⟩ := iterated f hf hx
  obtain ⟨W,hj,_⟩ := HCWCylinder.mapping f hf hx
  let j := jMap f
  let k := jMap j
  let a := mappingConeTarget f y
  let e := mappingConeTarget j a
  have he : q e = S x := (hq _).trans (hp.2.1 _)
  let Q : basedMap e (S x) := ⟨q,he⟩
  let R : basedMap (S x) e := ⟨r,by rw [← he]; exact hr.1⟩
  have P : q.comp k.val = p := ContinuousMap.ext hq
  have hqr := hr.2.2
  rw [he] at hqr
  have H : Exact k (⟨d,hd.2.1 _⟩ : basedMap e (S y)) := second j (HCWCylinder.cellular hj) (show y ∈ skeleton Y 0 from
    f.property ▸ hf 0 hx) d hd
  refine ⟨⟨p,hp.2.1 _⟩,⟨m,(hm x 1).trans (pole y _ _ (.inl unitInterval.symm_one))⟩,
    hp,hm,second f hf hx p hp,?_⟩
  intro Z _ z b
  change (b.val.comp p).HomotopicRel _ _ ↔ _
  rw [← P]
  change ((compose b Q).val.comp k.val).HomotopicRel _ _ ↔ _
  rw [H z (compose b Q)]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,?_⟩
    exact ((hs r hr).symm.comp_continuousMap c.val).trans
      ((pre h R).trans (hqr.comp_continuousMap b.val))
  rintro ⟨c,h⟩
  refine ⟨c,?_⟩
  exact (hr.2.1.symm.comp_continuousMap (c.val.comp d)).trans
    (pre (((hs r hr).comp_continuousMap c.val).trans h) Q)


lemma spInd {P : suspension x → Prop} (h : ∀ a t, P (sp x a t)) (b) : P b := by
  induction b using Quot.ind with
  | _ z => exact h (HCG.forgetK z).1 (HCG.forgetK z).2

lemma gen (x : X) : CompactlyGeneratedSpace (suspension x) :=
  compactlyGeneratedSpace_of_coinduced (show Continuous (suspensionPoint x) from
    continuous_quot_mk) rfl

lemma param [CompactlyGeneratedSpace X] (x : X) :
    Continuous fun p : X × I => sp x p.1 p.2 :=
  continuous_quot_mk.comp (product X I)

def up [CompactlyGeneratedSpace Y] (f : basedMap x y) : basedMap (S x) (S y) :=
  let G : C(X × I,suspension y) := ⟨fun p => sp y (f.val p.1) p.2,
    (param y).comp ((f.val.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  ⟨suspMap x G (by
    intro a t h
    apply Eq.trans _ (pole y (f.val x) 1 (.inr (.inl rfl))).symm
    apply pole
    rcases h with h|h|rfl
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr f.property)),pole y _ _ (.inr (.inl rfl))⟩

def adj [CompactlyGeneratedSpace X] (a : basedMap (S x) z) :
    basedMap x (Path.refl z) :=
  let L : X → Path z z := fun b =>
    { toFun := fun t => a.val (sp x b t)
      continuous_toFun := a.val.continuous.comp ((param x).comp (continuous_const.prodMk continuous_id))
      source' := (congrArg a.val (pole x b 0 (.inl rfl))).trans a.property
      target' := (congrArg a.val (pole x b 1 (.inr (.inl rfl)))).trans a.property }
  ⟨⟨L,Path.continuous_uncurry_iff.mp (a.val.continuous.comp (param x))⟩,
    Path.ext (funext fun t => (congrArg a.val (pole x x t (.inr (.inr rfl)))).trans a.property)⟩

def unadj (a : basedMap x (Path.refl z)) : basedMap (S x) z :=
  let G : C(X × I,Z) := ⟨fun p => a.val p.1 p.2,
    (a.val.continuous.comp continuous_fst).eval continuous_snd⟩
  ⟨suspMap x G (by
    intro b t h
    change a.val b t = a.val x 1
    rw [Path.target]
    rcases h with rfl|rfl|rfl
    · exact Path.source _
    · exact Path.target _
    rw [a.property]; rfl),Path.target _⟩

lemma adjRel [CompactlyGeneratedSpace X] (a b : basedMap (S x) z) :
    a.val.HomotopicRel b.val {S x} ↔ (adj a).val.HomotopicRel (adj b).val {x} := by
  constructor
  · rintro ⟨H⟩
    have fix (s : I) : H (s,S x) = z := (H.eq_fst s (mem_singleton _)).trans a.property
    let L : I × X → Path z z := fun p =>
      { toFun := fun t => H (p.1,sp x p.2 t)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk
          ((param x).comp (continuous_const.prodMk continuous_id)))
        source' := by rw [pole x _ 0 (.inl rfl)]; exact fix _
        target' := by rw [pole x _ 1 (.inr (.inl rfl))]; exact fix _ }
    refine ⟨{ toFun := L
              continuous_toFun := Path.continuous_uncurry_iff.mp (H.continuous.comp
                (continuous_fst.fst.prodMk ((param x).comp (continuous_fst.snd.prodMk continuous_snd))))
              map_zero_left := fun d => Path.ext (funext fun t => H.apply_zero (sp x d t))
              map_one_left := fun d => Path.ext (funext fun t => H.apply_one (sp x d t))
              prop' := ?_ }⟩
    intro s d hd
    have he : d = x := hd; subst d
    apply Path.ext
    funext t
    change H (s,sp x x t) = a.val (sp x x t)
    rw [pole x x t (.inr (.inr rfl))]
    exact H.eq_fst s (mem_singleton _)
  rintro ⟨H⟩
  let G : C((X × I) × I,Z) := ⟨fun p => H (p.2,p.1.1) p.1.2,
    (H.continuous.comp (continuous_snd.prodMk continuous_fst.fst)).eval continuous_fst.snd⟩
  have fix (s : I) : H (s,x) = Path.refl z :=
    (H.eq_fst s (mem_singleton _)).trans (adj a).property
  let D := suspMap x G.curry (by
    intro d t h
    apply ContinuousMap.ext
    intro s
    change H (s,d) t = H (s,x) 1
    rw [Path.target]
    rcases h with rfl|rfl|rfl
    · exact Path.source _
    · exact Path.target _
    rw [fix]; rfl)
  apply pathsRel D
  · exact spInd fun d t => congrArg (fun l : Path z z => l t) (H.apply_zero d)
  · exact spInd fun d t => congrArg (fun l : Path z z => l t) (H.apply_one d)
  intro s
  exact (Path.target (H (s,x))).trans a.property.symm


section
variable [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y] [CompactlyGeneratedSpace W]
  {f : basedMap x y} {g : basedMap y w}

lemma suspendExact (h : Exact f g) : Exact (up f) (up g) := by
  intro Z _ z b
  rw [adjRel (compose b (up f)) (zeroMap (S x) z)]
  change ((adj b).val.comp f.val).HomotopicRel (ContinuousMap.const _ (Path.refl z)) {x} ↔ _
  rw [h _ _]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨unadj c,(adjRel (compose (unadj c) (up g)) b).mpr hc⟩
  rintro ⟨c,hc⟩
  exact ⟨adj c,(adjRel (compose c (up g)) b).mp hc⟩

lemma stages (h : Exact f g) (n : ℕ) : Stage n f g := by
  induction n generalizing X Y W with
  | zero => exact h
  | succ n ih =>
    let := gen x
    let := gen y
    let := gen w
    exact ⟨up f,up g,fun _ _ => rfl,fun _ _ => rfl,ih (suspendExact h)⟩

lemma signed (h : Exact f g) (m : basedMap (S x) (S y))
    (hm : ∀ a t, m.val (sp x a t) = sp y (f.val a) (σ t)) :
    Exact m (up g) := by
  let R : basedMap (S x) (S x) := ⟨suspMap x
    ⟨fun p => sp x p.1 (σ p.2),(param x).comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩ (by
      intro a t ht
      change sp x a (σ t) = sp x x (σ 1)
      rw [pole x x _ (.inr (.inr rfl))]
      apply pole
      rcases ht with rfl|rfl|rfl
      · exact .inr (.inl unitInterval.symm_zero)
      · exact .inl unitInterval.symm_one
      exact .inr (.inr rfl)), pole x x _ (.inr (.inr rfl))⟩
  have e : m.val.comp R.val = (up f).val := by
    apply ContinuousMap.ext
    refine spInd ?_
    intro a t
    change m.val (sp x a (σ t)) = sp y (f.val a) t
    rw [hm,unitInterval.symm_symm]
  have e' : (up f).val.comp R.val = m.val :=
    ContinuousMap.ext (spInd fun a t => (hm a t).symm)
  intro Z _ z b
  rw [← suspendExact h z b]
  constructor
  · intro H
    rw [← e]
    exact pre H R
  intro H
  rw [← e']
  exact pre H R
end

theorem sequence : Spec.sequence.{u} := by
  intro X Y _ _ _ _ x y f hf hx
  obtain ⟨p,m,hp,hm,hj,hm'⟩ := rotate f hf hx
  obtain ⟨T,_,_⟩ := HCWCylinder.mapping f hf hx
  let := C1_6.cwGenerated X
  let := C1_6.cwGenerated Y
  let := C1_6.cwGenerated (mappingCone f)
  let := gen x
  let := gen y
  let := gen (mappingConeTarget f y)
  exact ⟨p,m,up (jMap f),hp,hm,fun _ _ => rfl,first f,
    fun n => ⟨stages hj n, stages hm' n, stages (signed (first f) m hm) n⟩⟩


section
variable [CompactlyGeneratedSpace X]

/-- Compact parameter families can be evaluated by testing on compact probes of X. -/
lemma family {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {F : A → basedMap x z} (h : Continuous F) :
    Continuous fun p : X × A => (F p.2).val p.1 := by
  let G : X → C(A,Z) := fun d => ⟨fun t => (F t).val d,
    (continuous_eval_const d).comp (continuous_subtype_val.comp h)⟩
  have hg : Continuous G := by
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro T k
    let aux {D : Type u} [TopologicalSpace D] [CompactSpace D] [T2Space D]
        (j : C(D,X)) : Continuous (fun p : D × A => (F p.2).val (j p.1)) := by
      have c : Continuous fun t => (F t).val.comp j :=
        (ContinuousMap.continuous_precomp j).comp (continuous_subtype_val.comp h)
      exact (ContinuousMap.continuous_uncurry_of_continuous (⟨_,c⟩ : C(A,C(D,Z)))).comp continuous_swap
    exact ContinuousMap.continuous_of_continuous_uncurry (G ∘ k) (aux (D := T) k)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G,hg⟩

abbrev Track (x : X) (z : Z) := Path (zeroMap x z) (zeroMap x z)

def track (a : basedMap (S x) z) : Track x z where
  toFun t := ⟨⟨fun d => a.val (sp x d t),a.val.continuous.comp
    ((param x).comp (continuous_id.prodMk continuous_const))⟩,
    (congrArg a.val (pole x x t (.inr (.inr rfl)))).trans a.property⟩
  continuous_toFun := continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry
    _ (a.val.continuous.comp ((param x).comp continuous_swap)))
  source' := Subtype.ext (ContinuousMap.ext fun d => ((adj a).val d).source)
  target' := Subtype.ext (ContinuousMap.ext fun d => ((adj a).val d).target)

lemma realize (p : Track x z) : ∃ a : basedMap (S x) z, track a = p := by
  let G : C(X × I,Z) := ⟨_,family p.continuous⟩
  have top (d : X) : G (d,1) = z := by
    change (p 1).val d = z
    rw [p.target]; rfl
  let a := suspMap x G (by
    intro d t h
    rw [top]
    rcases h with rfl|rfl|rfl
    · change (p 0).val d = z
      rw [p.source]; rfl
    · exact top _
    exact (p t).property)
  exact ⟨⟨a,top x⟩,Path.ext (funext fun t => Subtype.ext (ContinuousMap.ext fun d => rfl))⟩

lemma trackRel (a b : basedMap (S x) z) :
    a.val.HomotopicRel b.val {S x} ↔ (track a).Homotopic (track b) := by
  rw [adjRel]
  constructor
  · rintro ⟨H⟩
    let F : I × I → basedMap x z := fun p =>
      ⟨⟨fun d => H (p.1,d) p.2,
        (H.continuous.comp (continuous_const.prodMk continuous_id)).eval continuous_const⟩,
        congrArg (fun l : Path z z => l p.2)
          ((H.eq_fst p.1 (mem_singleton _)).trans (adj a).property)⟩
    refine ⟨{ toFun := F
              continuous_toFun := continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry
                _ ((H.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).eval continuous_fst.snd))
              map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun d =>
                congrArg (fun l : Path z z => l t) (H.apply_zero d))
              map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun d =>
                congrArg (fun l : Path z z => l t) (H.apply_one d))
              prop' := ?_ }⟩
    intro s t ht
    apply Subtype.ext
    apply ContinuousMap.ext
    intro d
    change H (s,d) t = (adj a).val d t
    rcases ht with rfl|ht
    · rw [Path.source,Path.source]
    have e : t = 1 := ht
    rw [e,Path.target,Path.target]
  rintro ⟨H⟩
  have c := family H.continuous
  let F : I × X → Path z z := fun p =>
    { toFun := fun t => (H (p.1,t)).val p.2
      continuous_toFun := c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      source' := by rw [H.source]; rfl
      target' := by rw [H.target]; rfl }
  refine ⟨{ toFun := F
            continuous_toFun := Path.continuous_uncurry_iff.mp (c.comp
              (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)))
            map_zero_left := fun d => Path.ext (funext fun t =>
              congrArg (fun l : basedMap x z => l.val d) (H.apply_zero t))
            map_one_left := fun d => Path.ext (funext fun t =>
              congrArg (fun l : basedMap x z => l.val d) (H.apply_one t))
            prop' := ?_ }⟩
  intro s d hd
  have e : d = x := hd
  subst d
  exact Path.ext (funext fun t => (H (s,t)).property.trans ((track a t).property.symm))
end


open Path.Homotopic.Quotient

abbrev loopGroup (w : W) : Group (Path.Homotopic.Quotient w w) where
  mul := Path.Homotopic.Quotient.trans
  one := Path.Homotopic.Quotient.refl w
  inv := Path.Homotopic.Quotient.symm
  mul_assoc := Path.Homotopic.Quotient.trans_assoc
  one_mul := Path.Homotopic.Quotient.refl_trans
  mul_one := Path.Homotopic.Quotient.trans_refl
  inv_mul_cancel := Path.Homotopic.Quotient.symm_trans

section
variable [CompactlyGeneratedSpace X]

def tracks (x : X) (z : Z) :
    basedClasses (S x) z ≃ Path.Homotopic.Quotient (zeroMap x z) (zeroMap x z) := by
  let F : basedClasses (S x) z → Path.Homotopic.Quotient (zeroMap x z) (zeroMap x z) :=
    Quotient.lift (fun a => mk (track a)) (fun a b h => eq.mpr ((trackRel a b).mp h))
  apply Equiv.ofBijective F
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound ((trackRel a b).mpr (Path.Homotopic.Quotient.exact h))
  intro p
  obtain ⟨p,rfl⟩ := mk_surjective p
  obtain ⟨a,rfl⟩ := realize p
  exact ⟨cls a,rfl⟩

def concat (a b : basedMap (S x) z) : basedMap (S x) z :=
  (realize ((track a).trans (track b))).choose

lemma concatTrack (a b : basedMap (S x) z) :
    track (concat a b) = (track a).trans (track b) :=
  (realize ((track a).trans (track b))).choose_spec

lemma concatAdj (a b : basedMap (S x) z) (d : X) :
    (adj (concat a b)).val d = ((adj a).val d).trans ((adj b).val d) := by
  apply Path.ext
  funext t
  change (track (concat a b) t).val d = _
  rw [concatTrack,Path.trans_apply,Path.trans_apply]
  split <;> rfl

abbrev suspensionGroup (x : X) (z : Z) : Group (basedClasses (S x) z) :=
  letI := loopGroup (zeroMap x z)
  (tracks x z).group

local instance sg (x : X) (z : Z) : Group (basedClasses (S x) z) := suspensionGroup x z

lemma concatCls (a b : basedMap (S x) z) : cls (concat a b) = cls a * cls b := by
  apply (tracks x z).injective
  change mk (track (concat a b)) = tracks x z ((tracks x z).symm (mk ((track a).trans (track b))))
  rw [concatTrack,Equiv.apply_symm_apply]

lemma zeroCls (x : X) (z : Z) : cls (zeroMap (S x) z) = 1 := by
  apply (tracks x z).injective
  change mk (track (zeroMap (S x) z)) =
    tracks x z ((tracks x z).symm (mk (Path.refl (zeroMap x z))))
  rw [Equiv.apply_symm_apply]
  rfl

lemma operations (x : X) (z : Z) : Operations x z := by
  refine ⟨zeroCls x z,?_,?_⟩
  · intro a b
    refine ⟨concat a b,concatCls a b,?_⟩
    intro d t
    change (∀ r : I, (r : ℝ) = 2 * t → (adj (concat a b)).val d t = (adj a).val d r) ∧
      (∀ r : I, (r : ℝ) = 2 * t - 1 → (adj (concat a b)).val d t = (adj b).val d r)
    rw [concatAdj,Path.trans_apply]
    constructor
    · intro r hr
      split
      · exact congrArg _ (Subtype.ext hr.symm)
      · linarith [r.property.2]
    intro r hr
    split
    · rename_i h
      have e : r = 0 := Subtype.ext (by change (r : ℝ) = 0; linarith [r.property.1])
      rw [e,Path.source]
      refine Eq.trans (congrArg ((adj a).val d) (show _ = (1 : I) from Subtype.ext ?_)) (Path.target _)
      change 2 * (t : ℝ) = 1
      linarith [r.property.1]
    exact congrArg _ (Subtype.ext hr.symm)
  intro a
  obtain ⟨b,hb⟩ := realize (track a).symm
  refine ⟨b,?_,fun d t => congrArg (fun p : Track x z => (p t).val d) hb⟩
  apply (tracks x z).injective
  change mk (track b) = tracks x z ((tracks x z).symm (mk (track a).symm))
  rw [hb,Equiv.apply_symm_apply]
end


section
variable [CompactlyGeneratedSpace X]
local instance generatedSuspension (x : X) : CompactlyGeneratedSpace (suspension x) := gen x
local instance sg₂ {T : Type u} [TopologicalSpace T] [CompactlyGeneratedSpace T]
    (b : T) (z : Z) : Group (basedClasses (S b) z) := suspensionGroup b z

abbrev Double (x : X) (z : Z) := basedMap (S (S x)) z

def inner (a b : Double x z) : Double x z := unadj (concat (adj a) (adj b))

lemma innerAt (a b : Double x z) (d : X) (s : I) :
    (adj (inner a b)).val (sp x d s) =
      (((adj (adj a)).val d).trans ((adj (adj b)).val d)) s :=
  congrArg (fun p : Path (Path.refl z) (Path.refl z) => p s) (concatAdj (adj a) (adj b) d)

lemma interchange (a b c d : Double x z) :
    inner (concat a b) (concat c d) = concat (inner a c) (inner b d) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  refine spInd ?_
  intro v t
  revert v
  refine spInd ?_
  intro e s
  change (adj (inner (concat a b) (concat c d))).val (sp x e s) t =
    (adj (concat (inner a c) (inner b d))).val (sp x e s) t
  rw [innerAt,concatAdj,innerAt,innerAt]
  apply congrArg (fun l : Path z z => l t)
  simp only [Path.trans_apply]
  split
  · exact concatAdj a b (sp x e ⟨2 * s,by constructor <;> linarith [s.property.1]⟩)
  · exact concatAdj c d (sp x e ⟨2 * s - 1,by constructor <;> linarith [s.property.2]⟩)

lemma innerUnits (a : Double x z) :
    cls (inner a (zeroMap (S (S x)) z)) = cls a ∧
    cls (inner (zeroMap (S (S x)) z) a) = cls a := by
  have h (b : Double x z) (e : cls (adj b) = cls (adj a)) : cls b = cls a :=
    Quotient.sound ((adjRel b a).mpr (Quotient.exact e))
  constructor
  · apply h
    change cls (concat (adj a) (zeroMap (S x) (Path.refl z))) = cls (adj a)
    rw [concatCls, zeroCls, mul_one]
  apply h
  change cls (concat (zeroMap (S x) (Path.refl z)) (adj a)) = cls (adj a)
  rw [concatCls, zeroCls, one_mul]

lemma comm (x : X) (z : Z) (a b : basedClasses (S (S x)) z) : a * b = b * a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      let o := zeroMap (S (S x)) z
      have aux (u v s t : Double x z) (e : cls (concat u v) = cls a)
          (e' : cls (concat s t) = cls b) :
          cls (inner a b) = cls (inner u s) * cls (inner v t) := by
        rw [← concatCls,← interchange]
        apply Quotient.sound
        apply (adjRel _ _).mpr
        refine Quotient.exact (s := basedSetoid (S x) (Path.refl z)) (a := adj (inner a b)) (b := adj (inner (concat u v) (concat s t))) ?_
        change cls (concat (adj a) (adj b)) =
          cls (concat (adj (concat u v)) (adj (concat s t)))
        rw [concatCls,concatCls]
        exact congrArg₂ (· * ·)
          (Quotient.sound ((adjRel _ _).mp (ContinuousMap.HomotopicRel.symm (Quotient.exact e))))
          (Quotient.sound ((adjRel _ _).mp (ContinuousMap.HomotopicRel.symm (Quotient.exact e'))))
      have l (v : Double x z) : cls (concat o v) = cls v := by
        rw [concatCls,show cls o = 1 from zeroCls _ _,one_mul]
      have r (v : Double x z) : cls (concat v o) = cls v := by
        rw [concatCls,show cls o = 1 from zeroCls _ _,mul_one]
      have e := (aux a o o b (r a) (l b)).symm.trans (aux o a b o (l a) (r b))
      unfold o at e
      rw [(innerUnits a).1,(innerUnits b).2] at e
      exact e

theorem groups : Spec.groups.{u} := by
  intro X Z _ _ _ x z
  exact ⟨⟨suspensionGroup x z, operations x z⟩,
    ⟨{ suspensionGroup (S x) z with mul_comm := comm x z },operations (S x) z⟩⟩
end
end JointTopology.Homotopy.Puppe

