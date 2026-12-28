import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HConeCollapse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6

noncomputable section
open P202.Cellular Set Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HConeCollapse
open HCG HCG.Spec HCGMaps HReplacements.Spec HCWQuotient HCWCylinder
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma descend {q : C(X,Y)} (hq : IsQuotientMap q) (g : C(X,Z))
    (h : Function.FactorsThrough g q) : ∃ r : C(Y,Z), ∀ x, r (q x) = g x :=
  ⟨hq.lift g h, fun x => DFunLike.congr_fun (hq.lift_comp g h) x⟩

lemma pathsRel {f g : C(X,Y)} {x : X} (H : C(X,C(I,Y)))
    (h₀ : ∀ a, H a 0 = f a) (h₁ : ∀ a, H a 1 = g a) (hx : ∀ t, H x t = f x) :
    f.HomotopicRel g {x} := by
  refine ⟨{ toFun := fun z => H z.2 z.1
            continuous_toFun := H.uncurry.continuous.comp continuous_swap
            map_zero_left := h₀
            map_one_left := h₁
            prop' := ?_ }⟩
  rintro t _ (rfl : _ = x)
  exact hx t

theorem collapse : Spec.collapse.{u} := by
  rintro X Y _ _ _ A a ⟨K⟩ q hq
  obtain ⟨g,H,he⟩ := P202.Topology.cwHomotopyExtension X X A (ContinuousMap.id X)
    (ContinuousMap.const _ a.val)
    { toFun := fun z => (K z).val
      continuous_toFun := continuous_subtype_val.comp K.continuous
      map_zero_left := fun b => congrArg Subtype.val (K.apply_zero b)
      map_one_left := fun b => congrArg Subtype.val (K.apply_one b) }
  have fix : ∀ t, H (t,a.val) = a.val :=
    fun t => (he t a).trans (congrArg Subtype.val (K.eq_fst t (mem_singleton a)))
  have endA (b : A) : g b.val = a.val :=
    (H.apply_one b.val).symm.trans ((he 1 b).trans (congrArg Subtype.val (K.apply_one b)))
  obtain ⟨r,hr⟩ := descend hq.1 g (by
    intro b c h
    rcases (hq.2 b c).mp h with rfl|⟨hb,hc⟩
    · rfl
    exact (endA ⟨b,hb⟩).trans (endA ⟨c,hc⟩).symm)
  refine ⟨r,(hr _).trans (endA a), ?_, ?_⟩
  · apply ContinuousMap.HomotopicRel.symm
    rw [show r.comp q = g from ContinuousMap.ext hr]
    refine ⟨⟨H,?_⟩⟩
    rintro t _ (rfl : _ = a.val)
    exact fix t
  let L : C(X,C(I,Y)) := ContinuousMap.curry
    ⟨fun z => q (H z.swap),q.continuous.comp (H.continuous.comp continuous_swap)⟩
  have onA (b : A) (t : I) : L b.val t = q a.val := by
    change q (H (t,b.val)) = _
    rw [he t b]
    exact (hq.2 _ _).mpr (.inr ⟨(K (t,b)).property,a.property⟩)
  obtain ⟨D,hD⟩ := descend hq.1 L (by
    intro b c h
    rcases (hq.2 b c).mp h with rfl|⟨hb,hc⟩
    · rfl
    exact ContinuousMap.ext fun t => (onA ⟨b,hb⟩ t).trans (onA ⟨c,hc⟩ t).symm)
  apply ContinuousMap.HomotopicRel.symm
  apply pathsRel D
  · intro y
    obtain ⟨b,rfl⟩ := hq.1.surjective y
    rw [hD]
    exact congrArg q (H.apply_zero b)
  · intro y
    obtain ⟨b,rfl⟩ := hq.1.surjective y
    rw [hD,ContinuousMap.comp_apply,hr]
    exact congrArg q (H.apply_one b)
  · intro t
    rw [hD]
    exact onA a t

variable {x : X} {y : Y} (f : HCG.Spec.basedMap x y)

def glueMap (l : C(reducedCone x,Z)) (r : C(Y,Z))
    (h : ∀ a, l (coneBase x a) = r (f.val a)) : C(mappingCone f,Z) :=
  ⟨Quot.lift (Sum.elim l r) (by intro a b e; cases e; exact h _),
    continuous_quot_lift _ (l.continuous.sumElim r.continuous)⟩

def coneMap (x : X) (g : C(X × I,Z))
    (h : ∀ a t, t = 1 ∨ a = x → g (a,t) = g (x,1)) : C(reducedCone x,Z) :=
  ⟨Quot.lift (g ∘ forgetK) (by
    rintro a _ ⟨ha,rfl⟩
    exact h _ _ ha),continuous_quot_lift _ (g.continuous.comp forgetContinuous)⟩

def suspMap (x : X) (g : C(X × I,Z))
    (h : ∀ a t, t = 0 ∨ t = 1 ∨ a = x → g (a,t) = g (x,1)) : C(suspension x,Z) :=
  ⟨Quot.lift (g ∘ forgetK) (by
    rintro a _ ⟨ha,rfl⟩
    exact h _ _ ha),continuous_quot_lift _ (g.continuous.comp forgetContinuous)⟩

lemma tip (x a : X) (t : I) (h : t = 1 ∨ a = x) : cp x a t = cp x x 1 :=
  Quot.sound ⟨h,rfl⟩

lemma pole (x a : X) (t : I) (h : t = 0 ∨ t = 1 ∨ a = x) : sp x a t = sp x x 1 :=
  Quot.sound ⟨h,rfl⟩

lemma coneInd {P : reducedCone x → Prop} (h : ∀ a t, P (cp x a t)) (b) : P b := by
  induction b using Quot.ind with
  | _ z => exact h (forgetK z).1 (forgetK z).2

lemma mapInd {P : mappingCone f → Prop} (l : ∀ a t, P (mappingConeCone f (cp x a t)))
    (r : ∀ b, P (mappingConeTarget f b)) (b) : P b := by
  induction b using Quot.ind with
  | _ z =>
    cases z with
    | inl c => exact coneInd (P := fun u => P (mappingConeCone f u)) l c
    | inr d => exact r d

def coneParam [CWStructure X] (x : X) : C(X × I,reducedCone x) :=
  ⟨fun z => cp x z.1 z.2,continuous_quot_mk.comp kcont⟩
def suspParam [CWStructure X] (x : X) : C(X × I,suspension x) :=
  ⟨fun z => sp x z.1 z.2,continuous_quot_mk.comp kcont⟩

lemma contract [CWStructure X] (x : X) :
    (ContinuousMap.id (reducedCone x)).HomotopicRel (ContinuousMap.const _ (cp x x 1))
      {cp x x 1} := by
  let G : C((X × I) × I,reducedCone x) :=
    ⟨fun z => cp x z.1.1 (max z.1.2 z.2), (coneParam x).continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.max continuous_snd))⟩
  let H := coneMap x G.curry (by
    intro a t h
    apply ContinuousMap.ext
    intro s
    change cp x a (max t s) = cp x x (max 1 s)
    rw [show max (1 : I) s = 1 from max_eq_left s.property.2]
    apply tip
    rcases h with rfl|e
    · exact .inl (max_eq_left s.property.2)
    exact .inr e)
  apply pathsRel H
  · refine coneInd ?_
    intro a t
    change cp x a (max t 0) = cp x a t
    rw [max_eq_left (show (0 : I) ≤ t from t.property.1)]
  · refine coneInd ?_
    intro a t
    exact tip x a (max t 1) (.inl (max_eq_right t.property.2))
  · intro t
    exact tip x x (max 1 t) (.inr rfl)

lemma collapsePart (i : X → Y) [CWStructure Y] (hi : Part i)
    (a : X) (ha : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const _ a) {a})
    (q : C(Y,Z)) (hq : Presents (range i) q) : ∃ r, InverseAt (i a) q r := by
  obtain ⟨hi,A,hA⟩ := hi
  let e : X ≃ₜ ↥A := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hA.symm)
  apply collapse A (e a) _ q (hA.symm ▸ hq)
  obtain ⟨H⟩ := ha
  refine ⟨{ toFun := fun z => e (H (z.1,e.symm z.2))
            continuous_toFun := e.continuous.comp (H.continuous.comp
              (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro b
    simp
  · intro b
    simp
  · rintro t _ (rfl : _ = e a)
    change e (H (t,e.symm (e a))) = e a
    rw [e.symm_apply_apply,H.eq_fst t (mem_singleton a)]
    rfl

lemma attached (a : X) :
    mappingConeCone f (cp x a 0) = mappingConeTarget f (f.val a) := joinEq f a

lemma basePt : mappingConeCone f (cp x x 1) = mappingConeTarget f y := by
  rw [← tip x x 0 (.inr rfl),attached,f.property]

lemma collapseCone [CWStructure X] [CWStructure Y] (hf : IsCellular f.val)
    (hx : x ∈ skeleton X 0) (hi : Part f.val)
    (p : C(Y,Z)) (hp : Presents (range f.val) p) :
    ∃ q : C(mappingCone f,Z), Presents (range (mappingConeCone f)) q ∧
      (∀ b, q (mappingConeTarget f b) = p b) ∧
      ∃ r, InverseAt (mappingConeTarget f y) q r := by
  let S := range (mappingConeCone f)
  have py (a : X) : p (f.val a) = p y :=
    (hp.2 _ _).mpr (.inr ⟨mem_range_self _,x,f.property⟩)
  let q := glueMap f (ContinuousMap.const _ (p y)) p (fun a => (py a).symm)
  let v : C(Y, Collapse S) := ⟨proj S ∘ mappingConeTarget f,
    continuous_quotient_mk'.comp (jMap f).val.continuous⟩
  have vm (a : X) : mappingConeTarget f (f.val a) ∈ S := ⟨_,attached f a⟩
  obtain ⟨w,hw⟩ := descend hp.1 v (by
    intro b c h
    rcases (hp.2 b c).mp h with rfl|⟨⟨a,rfl⟩,⟨d,rfl⟩⟩
    · rfl
    exact ((presents S).2 _ _).mpr (.inr ⟨vm a,vm d⟩))
  have back : ∀ z, w (q z) = proj S z := by
    refine mapInd f ?_ ?_
    · intro a t
      change w (p y) = _
      rw [hw]
      exact ((presents S).2 _ _).mpr (.inr ⟨⟨_,basePt f⟩,mem_range_self _⟩)
    exact hw
  have hq : Presents S q := by
    refine ⟨IsQuotientMap.of_comp (jMap f).val.continuous q.continuous hp.1,
      fun a b => ⟨fun e => ?_,?_⟩⟩
    · apply ((presents S).2 _ _).mp
      rw [← back,← back,e]
    rintro (rfl|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩) <;> rfl
  refine ⟨q,hq,fun _ => rfl,?_⟩
  obtain ⟨W,_,inc⟩ := HCWCylinder.mapping f hf hx
  rw [← basePt f]
  exact collapsePart _ (inc hi) _ (contract x) q hq

theorem inclusion : Spec.inclusion.{u} := by
  intro X Y _ _ _ _ x y f hf hx hi
  exact collapseCone f hf hx hi ⟨_,(presents (range f.val)).1.continuous⟩ (presents _)

lemma boundary [CWStructure X] : ∃ p, Boundary f p := by
  let S := range (mappingConeTarget f)
  let l := coneMap x (suspParam x) (fun a t h => pole x a t (.inr h))
  let p := glueMap f l (ContinuousMap.const _ (sp x x 1)) (fun a => pole x a 0 (.inl rfl))
  let i : C(reducedCone x,mappingCone f) :=
    ⟨mappingConeCone f,continuous_quot_mk.comp continuous_inl⟩
  let g : C(X × I,Collapse S) := ⟨_,continuous_quotient_mk'.comp
    (i.continuous.comp (coneParam x).continuous)⟩
  let w := suspMap x g (by
    intro a t h
    change proj S (mappingConeCone f (cp x a t)) = proj S (mappingConeCone f (cp x x 1))
    rcases h with rfl|h
    · rw [attached,basePt]
      exact ((presents S).2 _ _).mpr (.inr ⟨mem_range_self _,mem_range_self _⟩)
    rw [tip x a t h])
  have back : ∀ z, w (p z) = proj S z := by
    refine mapInd f ?_ ?_
    · exact fun _ _ => rfl
    intro b
    change proj S (mappingConeCone f (cp x x 1)) = _
    rw [basePt]
    exact ((presents S).2 _ _).mpr (.inr ⟨mem_range_self _,mem_range_self _⟩)
  refine ⟨p,⟨?_,fun a b => ⟨fun e => ?_,?_⟩⟩,fun _ => rfl,fun _ _ => rfl⟩
  · have h : Continuous (conePoint x) := continuous_quot_mk
    exact IsQuotientMap.of_comp (i.continuous.comp h) p.continuous
      (show IsQuotientMap (suspensionPoint x) from isQuotientMap_quot_mk)
  · apply ((presents S).2 _ _).mp
    rw [← back,← back,e]
  rintro (rfl|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩) <;> rfl

def reverseSusp [CWStructure Y] : C(suspension x,suspension y) :=
  suspMap x ⟨fun z => sp y (f.val z.1) (σ z.2), (suspParam y).continuous.comp
    ((f.val.continuous.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
    (by
      intro a t h
      change sp y (f.val a) (σ t) = sp y (f.val x) (σ 1)
      rw [f.property,pole y y _ (.inr (.inr rfl))]
      apply pole
      rcases h with rfl|rfl|rfl
      · exact .inr (.inl unitInterval.symm_zero)
      · exact .inl unitInterval.symm_one
      exact .inr (.inr f.property))

section
variable [CWStructure Y]

private lemma zle (t : I) : (0 : I) ≤ t := t.property.1
private lemma leu (t : I) : t ≤ (1 : I) := t.property.2

def outerTrack (y : Y) : C(reducedCone y,C(I,suspension y)) :=
  let G : C((Y × I) × I,suspension y) :=
    ⟨fun z => sp y z.1.1 (max z.1.2 z.2), (suspParam y).continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.max continuous_snd))⟩
  coneMap y G.curry (by
    intro b t h
    apply ContinuousMap.ext
    intro s
    change sp y b (max t s) = sp y y (max 1 s)
    rw [max_eq_left (leu s)]
    apply pole
    rcases h with rfl|rfl
    · exact .inr (.inl (max_eq_left (leu s)))
    exact .inr (.inr rfl))

def innerTrack : C(mappingCone f,C(I,suspension y)) :=
  let G : C((X × I) × I,suspension y) :=
    ⟨fun z => sp y (f.val z.1.1) (min z.2 (σ z.1.2)), (suspParam y).continuous.comp
      ((f.val.continuous.comp continuous_fst.fst).prodMk
        (continuous_snd.min (unitInterval.continuous_symm.comp continuous_fst.snd)))⟩
  let l := coneMap x G.curry (by
    intro a t h
    apply ContinuousMap.ext
    intro s
    change sp y (f.val a) (min s (σ t)) = sp y (f.val x) (min s (σ 1))
    rw [f.property,pole y y _ (.inr (.inr rfl))]
    apply pole
    rcases h with rfl|rfl
    · rw [unitInterval.symm_one,min_eq_right (zle s)]
      exact .inl rfl
    exact .inr (.inr f.property))
  glueMap f l (suspParam y).curry (by
    intro a
    apply ContinuousMap.ext
    intro s
    change sp y (f.val a) (min s (σ 0)) = sp y (f.val a) s
    rw [unitInterval.symm_zero,min_eq_left (leu s)])

def trackMap : C(mappingCone (jMap f),C(I,suspension y)) :=
  glueMap (jMap f) (outerTrack y) (innerTrack f) (by
    intro b
    apply ContinuousMap.ext
    intro s
    change sp y b (max 0 s) = sp y b s
    rw [max_eq_right (zle s)])

lemma sign (p : C(mappingCone f,suspension x)) (hp : Boundary f p)
    (d : C(mappingCone (jMap f),suspension y)) (hd : Boundary (jMap f) d)
    (q : C(mappingCone (jMap f),suspension x))
    (pres : Presents (range (mappingConeCone (jMap f))) q)
    (hq : ∀ b, q (mappingConeTarget (jMap f) b) = p b)
    (r : C(suspension x,mappingCone (jMap f)))
    (hr : InverseAt (mappingConeTarget (jMap f) (mappingConeTarget f y)) q r) :
    (d.comp r).HomotopicRel (reverseSusp f) {sp x x 1} := by
  let j := jMap f
  let b₀ := mappingConeTarget j (mappingConeTarget f y)
  have qb : q b₀ = sp x x 1 := (hq _).trans (hp.2.1 _)
  have h0 : ∀ u, trackMap f u 0 = d u := by
    refine mapInd j ?_ ?_
    · intro b t
      rw [hd.2.2]
      change sp y b (max t 0) = _
      rw [max_eq_left (zle t)]
    intro b
    rw [hd.2.1]
    revert b
    refine mapInd f ?_ ?_
    · intro a t
      exact pole y (f.val a) (min 0 (σ t)) (.inl (min_eq_left (zle _)))
    intro b
    exact pole y b 0 (.inl rfl)
  have rev : reverseSusp f (sp x x 1) = sp y y 1 :=
    pole y (f.val x) (σ 1) (.inl unitInterval.symm_one)
  have h1 : ∀ u, trackMap f u 1 = reverseSusp f (q u) := by
    refine mapInd j ?_ ?_
    · intro b t
      have eq : q (mappingConeCone j (cp y b t)) = q b₀ :=
        (pres.2 _ _).mpr (.inr ⟨mem_range_self _,⟨_,basePt j⟩⟩)
      rw [eq,qb,rev]
      exact pole y b (max t 1) (.inr (.inl (max_eq_right (leu t))))
    intro b
    rw [hq]
    revert b
    refine mapInd f ?_ ?_
    · intro a t
      rw [hp.2.2]
      change sp y (f.val a) (min 1 (σ t)) = sp y (f.val a) (σ t)
      rw [min_eq_right (leu _)]
    intro b
    rw [hp.2.1,rev]
    exact pole y b 1 (.inr (.inl rfl))
  have rel := hr.2.2.comp_continuousMap (reverseSusp f)
  rw [qb] at rel
  apply ContinuousMap.HomotopicRel.trans _ rel
  refine pathsRel ((trackMap f).comp r) (fun a => h0 (r a)) (fun a => h1 (r a)) ?_
  intro t
  have rb : r (sp x x 1) = b₀ := qb ▸ hr.1
  simp only [ContinuousMap.comp_apply,rb]
  exact (pole y y t (.inr (.inr rfl))).trans (hd.2.1 _).symm

end

theorem iterated : Spec.iterated.{u} := by
  intro X Y _ _ _ _ x y f hf hx
  obtain ⟨W,h,_⟩ := HCWCylinder.mapping f hf hx
  have hy : y ∈ skeleton Y 0 := f.property ▸ hf 0 hx
  obtain ⟨p,hp⟩ := boundary f
  obtain ⟨d,hd⟩ := boundary (jMap f)
  obtain ⟨q,pres,hq,inv⟩ := collapseCone (jMap f) (cellular h) hy (partOf h) p hp.1
  exact ⟨p,d,q,reverseSusp f,hp,hd,pres,hq,fun _ _ => rfl,inv,sign f p hp d hd q pres hq⟩

end JointTopology.Homotopy.HConeCollapse
