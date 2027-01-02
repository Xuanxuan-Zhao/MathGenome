import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFamilies

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreSectionModel
open FibreEvaluationSpec ThomFamily SectionModel
universe u
variable {X : TopCat.{u}} {D E F : Sectioned X}

theorem transport : SectionModel.transport.{u} := by
  intro X U Y p hp f g K
  obtain ⟨s,L,hs,h₀,h,h₁,_⟩ := ThomFamilies.transport p hp K
  obtain ⟨t,ht,a,b,_⟩ := ThomFamilies.Change.transportInverse hp K
    (s := s) ⟨hs,L,h₀,h,h₁⟩
  exact ⟨s,t,hs,ht.1,⟨L,h₀,h,h₁⟩,a,b⟩

private def clip := Set.projIcc (0 : ℝ) 1 zero_le_one
private lemma clip_val (t : I) : clip t = t := Set.projIcc_val _ t
private lemma c0 : clip 0 = 0 := clip_val 0
private lemma c1 : clip 1 = 1 := clip_val 1

private lemma join {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    (F G : C(I × Z,Y)) (h : ∀ z, F (1,z) = G (0,z)) :
    ∃ H : C(I × I × Z,Y), (∀ s z, H (0,s,z) = F (s,z)) ∧
      (∀ t z, H (t,0,z) = F (0,z)) ∧ (∀ t z, H (t,1,z) = G (t,z)) ∧
      ∀ t s z, (∃ a, H (t,s,z) = F (a,z)) ∨ (∃ a, H (t,s,z) = G (a,z)) := by
  let r : I × I × Z → ℝ := fun w => (w.2.1 : ℝ) * (1 + (w.1 : ℝ))
  have hr : Continuous r := by unfold r; fun_prop
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  let H : C(I × I × Z,Y) := ⟨fun w => if r w ≤ 1 then F (clip (r w),w.2.2)
      else G (clip (r w - 1),w.2.2), by
    refine continuous_if_le hr continuous_const
      (F.continuous.comp ((hc.comp hr).prodMk continuous_snd.snd)).continuousOn
      (G.continuous.comp ((hc.comp (hr.sub continuous_const)).prodMk continuous_snd.snd)).continuousOn ?_
    intro w hw
    simp only [hw,sub_self,c0,c1,h]⟩
  refine ⟨H,?_,?_,?_,?_⟩
  · intro s z
    simp [H,r,clip_val,s.property.2]
  · intro t z
    simp [H,r,c0]
  · intro t z
    simp only [H,r,ContinuousMap.coe_mk,show ((1 : I) : ℝ) = 1 from rfl,one_mul,add_sub_cancel_left,clip_val]
    split
    · rename_i ht
      have he : t = 0 := Subtype.ext (le_antisymm (by change (t : ℝ) ≤ 0; linarith) t.property.1)
      subst t
      simp [c1,h]
    · rfl
  · intro t s z
    simp only [H,ContinuousMap.coe_mk]
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩

theorem prism : SectionModel.prism.{u} := by
  intro X Z E r A F G h hf hg af ag
  obtain ⟨H,a,b,c,d⟩ := join F G h
  refine ⟨H,a,b,c,?_,?_⟩
  · intro t s z
    rcases d t s z with ⟨i,e⟩ | ⟨i,e⟩
    · rw [e,hf]
    · rw [e,hg]
  · intro t s z hz
    rcases d t s z with ⟨i,e⟩ | ⟨i,e⟩
    · rw [e,af i z hz]
    · rw [e,ag i z hz]

theorem replace : SectionModel.replace.{u} := by
  intro X E
  constructor
  · intro Z h f hf
    let F : C(I × Z,X) := ⟨fun w => (f w.2).val.2 w.1,
      continuous_eval.comp (((continuous_subtype_val.comp
        (f.continuous.comp continuous_snd)).snd).prodMk continuous_fst)⟩
    obtain ⟨H,a,b,c,_⟩ := join F h hf
    let K : C((I × Z) × I,X) :=
      ⟨fun w => H (w.1.1,w.2,w.1.2),H.continuous.comp
        (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))⟩
    refine ⟨⟨fun w => ⟨((f w.2).val.1,K.curry w),
      (f w.2).property.trans (b w.1 w.2).symm⟩,
      (((continuous_subtype_val.comp (f.continuous.comp continuous_snd)).fst).prodMk
        K.curry.continuous).subtype_mk _⟩,?_,c⟩
    exact fun z => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => a s z))
  · let K : C((I × (paths E).total) × I,X) := ⟨fun w => w.1.2.val.2 (min w.1.1 w.2),
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.snd).snd.prodMk
        (continuous_fst.fst.min continuous_snd))⟩
    let H : C(I × (paths E).total,(paths E).total) := ⟨fun w => ⟨(w.2.val.1,K.curry w),by
      change E.proj w.2.val.1 = w.2.val.2 (min w.1 0)
      rw [min_eq_right (show (0 : I) ≤ w.1 from w.1.property.1)]
      exact w.2.property⟩,
      ((continuous_subtype_val.comp continuous_snd).fst.prodMk K.curry.continuous).subtype_mk (fun w => w.2.property.trans (congrArg w.2.val.2 (min_eq_right (show (0 : I) ≤ w.1 from w.1.property.1)).symm))⟩
    refine ⟨H,?_,?_,?_⟩
    · intro z
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
      change z.val.2 (min 0 s) = E.proj z.val.1
      rw [min_eq_left (show (0 : I) ≤ s from s.property.1),z.property]
    · intro z
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
      exact congrArg z.val.2 (min_eq_right s.property.2)
    · intro t z
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

private lemma maps_ext {f g : Maps D E} (h : ∀ z, f.map z = g.map z) : f = g := by
  cases f
  cases g
  congr
  exact ContinuousMap.ext h

private def curry (f : Maps D.suspend E) : Maps D (loops E) := by
  let H : C(D.total × I,E.total) :=
    f.map.comp (D.latitude.comp ⟨Prod.swap,continuous_swap⟩)
  have a (z : D.total) : H (z,0) = E.sec (D.proj z) :=
    (congrArg f.map (show D.latitude (0,z) = D.suspend.sec (D.proj z) from
      Quot.sound (.left z))).trans (f.based _)
  have b (z : D.total) (t : I) : E.proj (H (z,t)) = D.proj z :=
    f.over (D.latitude (t,z))
  refine ⟨⟨fun z => ⟨H.curry z,?_,?_,?_⟩,
    H.curry.continuous.subtype_mk _⟩,fun z => b z 0,?_,fun _ h => h.elim⟩
  · exact (a z).trans (congrArg E.sec (b z 0).symm)
  · exact (congrArg f.map (show D.latitude (1,z) = D.suspend.sec (D.proj z) from
      Quot.sound (.right z))).trans ((f.based _).trans (a z).symm)
  · exact fun t => (b z t).trans (b z 0).symm
  · intro x
    exact Subtype.ext (ContinuousMap.ext fun t =>
      (congrArg f.map (show D.latitude (t,D.sec x) = D.suspend.sec x from
        Quot.sound (.axis t x))).trans (f.based x))

private def uncurry (f : Maps D (loops E)) : Maps D.suspend E := by
  let H : C(I × D.total,E.total) := ⟨fun w => (f.map w.2).val w.1,
    continuous_eval.comp ((continuous_subtype_val.comp
      (f.map.continuous.comp continuous_snd)).prodMk continuous_fst)⟩
  have a (z : D.total) : (f.map z).val 0 = E.sec (D.proj z) :=
    (f.map z).property.1.trans (congrArg E.sec (f.over z))
  refine ⟨⟨Quot.lift (Sum.elim E.sec H) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨E.sec.continuous,H.continuous⟩)⟩,?_,fun _ => rfl,fun _ h => h.elim⟩
  · intro _ _ h
    cases h with
    | left z => exact a z
    | right z => exact (f.map z).property.2.1.trans (a z)
    | axis t x => exact congrArg (fun z : LoopTotal E => z.val t) (f.based x)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x | ⟨t,z⟩
      · exact E.law x
      · exact ((f.map z).property.2.2 t).trans (f.over z)

private def loopEquiv (D E : Sectioned X) : Maps D.suspend E ≃ Maps D (loops E) where
  toFun := curry
  invFun := uncurry
  left_inv f := by
    apply maps_ext
    intro z
    induction z using Quot.ind with
    | _ z =>
      cases z with
      | inl x => exact (f.based x).symm
      | inr => rfl
  right_inv _ := maps_ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)

private def many (D : Sectioned X) : ∀ (E : Sectioned X) (n : ℕ),
    Maps (stage D n) E ≃ Maps D (iter E n)
  | _, 0 => Equiv.refl _
  | E, n+1 => (loopEquiv (stage D n) E).trans (many D (loops E) n)

theorem adjunction : SectionModel.adjunction.{u} := by
  intro O
  refine ⟨⟨many,fun _ _ _ => rfl,fun _ _ _ f => ⟨curry f,rfl,fun _ _ => rfl⟩,?_⟩⟩
  intro X D F E n v f g h
  induction n generalizing E with
  | zero =>
    rw [O.start] at h
    exact h
  | succ n ih =>
    apply ih (loops E) (curry f) (curry g)
    intro z
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    exact (h ((stage D n).latitude (t,z))).trans (congrArg f.map (O.step v n t z))

open FibreCone in
theorem fibre : SectionModel.fibre.{u} := by
  intro X D F E v
  let R := Σ f : Maps F E, {H : C(I × D.total,E.total) //
    (∀ z, H (0,z) = f.map (v.map z)) ∧ (∀ z, H (1,z) = E.sec (D.proj z)) ∧
    (∀ t z, E.proj (H (t,z)) = D.proj z) ∧ ∀ t x, H (t,D.sec x) = E.sec x}
  let out : Maps (cone v) E → R := fun g =>
    ⟨⟨g.map.comp (incl v).map,fun z => g.over ((incl v).map z),g.based,fun _ h => h.elim⟩,
      g.map.comp (cyl v),fun z => congrArg g.map (Quot.sound (.bottom z)),
      fun z => (congrArg g.map (show cyl v (1,z) = (cone v).sec (D.proj z) from
        Quot.sound (.top z))).trans (g.based _),
      fun t z => g.over (cyl v (t,z)),
      fun t x => (congrArg g.map (show cyl v (t,D.sec x) = (cone v).sec x from
        Quot.sound (.axis t x))).trans (g.based x)⟩
  let back : R → Maps (cone v) E := by
    rintro ⟨f,H,a,b,c,d⟩
    refine ⟨⟨Quot.lift (Sum.elim f.map H) ?_,continuous_quot_lift _
      (continuous_sumElim.mpr ⟨f.map.continuous,H.continuous⟩)⟩,?_,f.based,fun _ h => h.elim⟩
    · intro _ _ h
      cases h with
      | bottom z => exact a z
      | top z => exact (b z).trans (f.based _).symm
      | axis t x => exact (d t x).trans (f.based _).symm
    · intro z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z | ⟨t,z⟩
        · exact f.over z
        · exact c t z
  refine ⟨⟨out,back,?_,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ _ => rfl⟩
  intro g
  apply maps_ext
  intro z
  induction z using Quot.ind with
  | _ z => cases z <;> rfl

open Relative in
theorem restrictionModel : SectionModel.restrictionModel.{u} := by
  intro X D E A
  let R := Σ f : Maps D E, Trivialization f A
  let out : Maps (obj D A) E → R := fun g =>
    ⟨⟨g.map.comp (includeBase D A).map,fun z => g.over ((includeBase D A).map z),
      g.based,fun _ h => h.elim⟩,
      g.map.comp (cylinder D A),fun z => congrArg g.map (Quot.sound (.bottom z)),
      fun z => (congrArg g.map (show cylinder D A (1,z) = (obj D A).sec (D.proj z.val)
        from Quot.sound (.top z))).trans (g.based _),
      fun t z => g.over (cylinder D A (t,z)),
      fun t x => (congrArg g.map (show cylinder D A (t,axisPoint D A x) = (obj D A).sec x.val
        from Quot.sound (.axis t x))).trans (g.based _)⟩
  let back : R → Maps (obj D A) E := by
    rintro ⟨f,H⟩
    refine ⟨⟨Quot.lift (Sum.elim f.map H.H) ?_,continuous_quot_lift _
      (continuous_sumElim.mpr ⟨f.map.continuous,H.H.continuous⟩)⟩,?_,f.based,fun _ h => h.elim⟩
    · intro _ _ h
      cases h with
      | bottom z => exact H.start z
      | top z => exact (H.finish z).trans (f.based _).symm
      | axis t x => exact (H.axis t x).trans (f.based _).symm
    · intro z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z | ⟨t,z⟩
        · exact f.over z
        · exact H.over t z
  refine ⟨⟨out,back,?_,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  · intro g
    apply maps_ext
    intro z
    induction z using Quot.ind with
    | _ z => cases z <;> rfl
  · intro B h g f
    constructor
    · exact fun e => ⟨fun z => e ((includeBase D B).map z),fun t z => e (cylinder D B (t,z))⟩
    · rintro ⟨a,b⟩ z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z | ⟨t,z⟩
        · exact a z
        · exact b t z

open SectionDegree Relative
variable {O : Operations.{u}} (P : Precomposition O) (J : Adjunction O)

abbrev coords (D E : Sectioned X) (n : ℤ) (m : ℕ) :=
  (J.e (stage D (-n).toNat) (stage (stage E n.toNat) m) m).trans
    (J.e D (iter (stage (stage E n.toNat) m) m) (-n).toNat)

lemma restriction_rep (E : Sectioned X) (v : Maps D F) (n : ℤ) (m : ℕ)
    (f : Maps (stage (stage F (-n).toNat) m) (stage (stage E n.toNat) m)) :
    ∃ g : Maps (stage (stage D (-n).toNat) m) (stage (stage E n.toNat) m),
      restriction O P E v n (cls (D := stage F (-n).toNat) (E := stage E n.toNat) m f) =
        cls (D := stage D (-n).toNat) (E := stage E n.toNat) m g ∧
      ∀ z, (coords J D E n m g).map z = (coords J F E n m f).map (v.map z) := by
  obtain ⟨g,h,hg⟩ := P.formula (stage E n.toNat) (O.liftMap v (-n).toNat) m f
  refine ⟨g,h,?_⟩
  exact J.natural D F _ _ v _ _
    (J.natural _ _ _ _ (O.liftMap v (-n).toNat) f g hg)

lemma range_iff (D E : Sectioned X) (A : Set X) (n : ℤ) (x : degree O D E n) :
    x ∈ (restriction O P E (includeBase D A) n).range ↔ filtered D E O J A n x := by
  constructor
  · rintro ⟨y,rfl⟩
    change Stable (stage (obj D A) (-n).toNat) (stage E n.toNat) ∅ at y
    induction y using Quot.ind with
    | _ y =>
      obtain ⟨m,g⟩ := y
      obtain ⟨f,h,hf⟩ := restriction_rep P J E (includeBase D A) n m g
      obtain ⟨e,b,_,_⟩ := restrictionModel D (iter (iter (stage (stage E n.toNat) m) m)
        (-n).toNat) A
      let w := coords J (obj D A) E n m g
      have he : coords J D E n m f = (e w).1 :=
        maps_ext fun z => (hf z).trans (b w z).symm
      refine ⟨m,f,h,?_⟩
      exact ⟨he.symm ▸ (e w).2⟩
  · rintro ⟨m,f,rfl,⟨H⟩⟩
    obtain ⟨e,b,_,_⟩ := restrictionModel D (iter (iter (stage (stage E n.toNat) m) m)
      (-n).toNat) A
    let w := e.symm ⟨coords J D E n m f,H⟩
    let g := (coords J (obj D A) E n m).symm w
    obtain ⟨f',h,hf⟩ := restriction_rep P J E (includeBase D A) n m g
    have he : f' = f := by
      apply (coords J D E n m).injective
      apply maps_ext
      intro z
      rw [hf]
      unfold g
      rw [Equiv.apply_symm_apply,← b]
      unfold w
      rw [Equiv.apply_symm_apply]
    subst f'
    exact ⟨cls (D := stage (obj D A) (-n).toNat) (E := stage E n.toNat) m g,h⟩

private lemma flatten (D : Sectioned X) (r s : ℕ) :
    stage (stage D r) s = stage D (r+s) := by
  induction s with
  | zero => rfl
  | succ s e => exact congrArg Sectioned.suspend e

theorem tower : SectionModel.tower.{u} := by
  intro O P L h X U V _ _ p q k l B
  obtain ⟨J⟩ := adjunction O
  obtain ⟨laws,C,T,S,pres,lim⟩ := h X (source p l B) (target q k)
  refine ⟨⟨J,laws,C,T,S,pres,lim,?_,fun a n x => range_iff P J _ _ _ n x⟩⟩
  intro a b
  change degree O (stage (tensor (fibreCone p) B) l) (stage (paths (fibreCone q)) k)
    (a-b) ≃+ normalized O p q k l B (b-a)
  unfold degree normalized
  rw [flatten,flatten,neg_sub,neg_sub]


theorem diskTest : SectionModel.diskTest.{u} := by
  intro X Z Y _ _ a r hr f
  constructor
  · exact fun h _ _ _ => h.comp continuous_subtype_val.snd
  intro h
  apply continuous_iff_isClosed.mpr
  intro S hS
  let C := {c : Σ n, Cell X n // (c.1 : ℤ) ≤ a}
  let W (c : C) := {w : Disk c.val.1 × Z | characteristic X c.val.1 c.val.2 w.1 = r w.2}
  let B (c : C) := (fun w : W c => w.val.2) '' ((fun w : W c => f w.val.2) ⁻¹' S)
  have hc (c : C) : IsClosed (W c) :=
    isClosed_eq ((characteristic X c.val.1 c.val.2).continuous.comp continuous_fst)
      (r.continuous.comp continuous_snd)
  have hb (c : C) : IsClosed (B c) := by
    have cl : IsClosedMap (fun w : W c => w.val.2) :=
      isClosedMap_snd_of_compactSpace.comp (hc c).isClosedMap_subtype_val
    exact cl _ (hS.preimage (h _ c.property c.val.2))
  have he : f ⁻¹' S = ⋃ c, B c := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn,hz'⟩ := Set.mem_iUnion₂.mp (hr z)
      obtain ⟨c,x,hx⟩ := Set.mem_iUnion.mp hz'
      exact Set.mem_iUnion.mpr ⟨⟨⟨n,c⟩,hn⟩,⟨(interiorInclusion n x,z),hx⟩,hz,rfl⟩
    · intro hz
      obtain ⟨c,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
      exact hw
  rw [he]
  exact isClosed_iUnion_of_finite hb

private lemma family {A : Set X} {Y : TopCat.{u}} (b : C(D.total,Y))
    (v : C(I × I × part D A,Y))
    (h : ∀ t z, v (t,0,z) = b z.val)
    (k : ∀ t s x, v (t,s,axisPoint D A x) = b (D.sec x.val)) :
    ∃ H : C(I × (collar D A).total,Y),
      (∀ t z, H (t,(root D A).map z) = b z) ∧
      ∀ t s z, H (t,strip D A (s,z)) = v (t,s,z) := by
  let a : C(D.total,C(I,Y)) := ⟨fun z => .const I (b z),
    ContinuousMap.continuous_const'.comp b.continuous⟩
  let c := (v.comp (⟨Prod.swap,continuous_swap⟩ : C((I × part D A) × I,I × I × part D A))).curry
  let w : C((collar D A).total,C(I,Y)) := ⟨Quot.lift (Sum.elim a c) (by
    intro _ _ e
    cases e with
    | bottom z => exact ContinuousMap.ext fun t => h t z
    | axis s x => exact ContinuousMap.ext fun t => k t s x),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨a.continuous,c.continuous⟩)⟩
  exact ⟨w.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun _ _ => rfl,fun _ _ _ => rfl⟩

private lemma collar_ind {A : Set X} {P : (collar D A).total → Prop}
    (b : ∀ z, P ((root D A).map z)) (v : ∀ t z, P (strip D A (t,z))) : ∀ z, P z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with z | ⟨t,z⟩
    · exact b z
    · exact v t z

private lemma bottom {A : Set X} (z : part D A) :
    strip D A (0,z) = (root D A).map z.val := Quot.sound (.bottom z)
private lemma axis {A : Set X} (s : I) (x : A) :
    strip D A (s,axisPoint D A x) = (collar D A).sec x.val := Quot.sound (.axis s x)

theorem cylinders : SectionModel.cylinders.{u} := by
  intro X D A
  constructor
  · let v : C(I × I × part D A,(collar D A).total) :=
      ⟨fun w => strip D A (min w.1 w.2.1,w.2.2),(strip D A).continuous.comp
        ((continuous_fst.min continuous_snd.fst).prodMk continuous_snd.snd)⟩
    obtain ⟨H,b,c⟩ := family (D := D) (A := A) (Y := (collar D A).total)
      (root D A).map v (fun t z => by
        change strip D A (min t 0,z) = _
        rw [min_eq_right (show (0 : I) ≤ t from t.property.1),bottom])
      (fun t s x => axis _ x)
    refine ⟨H,b,c,?_,?_,?_⟩
    · intro t
      apply collar_ind
      · intro z
        rw [b]
      · intro s z
        rw [c]
        rfl
    · refine collar_ind (b 1) ?_
      intro s z
      rw [c]
      change strip D A (min 1 s,z) = _
      rw [min_eq_right (show s ≤ (1 : I) from s.property.2)]
    · refine collar_ind (fun z => ⟨z,(b 0 z).symm⟩) ?_
      intro s z
      refine ⟨z.val,?_⟩
      rw [c]
      change _ = strip D A (min 0 s,z)
      rw [min_eq_left (show (0 : I) ≤ s from s.property.1),bottom]
  intro E
  constructor
  · let R := {f : Maps (collar D A) E // ∀ z, f.map (strip D A (1,z)) = E.sec (D.proj z.val)}
    let q : Maps (collar D A) (obj D A) := by
      refine ⟨⟨Quot.lift (Sum.elim (includeBase D A).map (cylinder D A)) ?_,
        continuous_quot_lift _ (continuous_sumElim.mpr
          ⟨(includeBase D A).map.continuous,(cylinder D A).continuous⟩)⟩,?_,fun _ => rfl,fun _ h => h.elim⟩
      · intro _ _ h
        cases h with
        | bottom z => exact Quot.sound (.bottom z)
        | axis t x => exact Quot.sound (.axis t x)
      · exact collar_ind (fun _ => rfl) (fun _ _ => rfl)
    let out : Maps (obj D A) E → R := fun g =>
      ⟨⟨g.map.comp q.map,fun z => (g.over _).trans (q.over z),g.based,fun _ h => h.elim⟩,
        fun z => (congrArg g.map (show cylinder D A (1,z) = (obj D A).sec (D.proj z.val)
          from Quot.sound (.top z))).trans (g.based _)⟩
    let back : R → Maps (obj D A) E := by
      rintro ⟨f,hf⟩
      refine ⟨⟨Quot.lift (Sum.elim (f.map.comp (root D A).map) (f.map.comp (strip D A))) ?_,
        continuous_quot_lift _ (continuous_sumElim.mpr
          ⟨(f.map.comp (root D A).map).continuous,(f.map.comp (strip D A)).continuous⟩)⟩,
          ?_,f.based,fun _ h => h.elim⟩
      · intro _ _ h
        cases h with
        | bottom z => exact congrArg f.map (bottom z)
        | axis t x => exact congrArg f.map (axis t x)
        | top z => exact (hf z).trans (f.based _).symm
      · intro z
        induction z using Quot.ind with
        | _ z =>
          rcases z with z | ⟨t,z⟩
          · exact f.over ((root D A).map z)
          · exact f.over (strip D A (t,z))
    refine ⟨⟨out,back,?_,?_⟩,fun _ _ => rfl,fun _ _ _ => rfl⟩
    · intro f
      apply maps_ext
      intro z
      induction z using Quot.ind with
      | _ z => cases z <;> rfl
    · intro f
      exact Subtype.ext (maps_ext (collar_ind (fun _ => rfl) (fun _ _ => rfl)))
  · intro f K a b c
    obtain ⟨v,h₀,hb,h₁,hv⟩ := join (f.map.comp (strip D A)) K (fun z => (a z).symm)
    obtain ⟨H,d,e⟩ := family (D := D) (A := A) (Y := E.total) (f.map.comp (root D A).map) v
      (fun t z => (hb t z).trans (congrArg f.map (bottom z))) (by
        intro t s x
        rcases hv t s (axisPoint D A x) with ⟨i,h⟩ | ⟨i,h⟩
        · exact h.trans (congrArg f.map (axis i x))
        · exact h.trans ((c i x).trans (f.based _).symm))
    refine ⟨H,collar_ind (d 0) (fun t z => (e 0 t z).trans (h₀ t z)),
      fun t z => (e t 1 z).trans (h₁ t z),d,?_⟩
    intro t
    apply collar_ind
    · intro z
      rw [d]
      exact f.over _
    · intro s z
      rw [e]
      rcases hv t s z with ⟨i,h⟩ | ⟨i,h⟩
      · rw [h]
        exact f.over (strip D A (i,z))
      · rw [h]
        exact b i z


open FibreCone

/-- The shifted connecting map forgets a specified nullhomotopy along the
suspended restriction. This works for an arbitrary arrow, in particular
the change of skeletal trivialization in the section tower. -/
lemma connecting_rep (E : Sectioned X) (v : Maps D F) (m : ℕ)
    (g : Maps (stage (cone v) m) (stage E m)) :
    ∃ (f : Maps (stage F m) (stage E m)) (H : C(I × D.total,(iter (stage E m) m).total)),
      P.pre E (incl v) (cls (D := cone v) (E := E) m g) = cls (D := F) (E := E) m f ∧
      (∀ z, H (0,z) = (J.e F (stage E m) m f).map (v.map z)) ∧
      (∀ z, H (1,z) = (iter (stage E m) m).sec (D.proj z)) ∧
      (∀ t z, (iter (stage E m) m).proj (H (t,z)) = D.proj z) ∧
      (∀ t x, H (t,D.sec x) = (iter (stage E m) m).sec x) ∧
      ∀ t z, H (t,z) = (J.e (cone v) (stage E m) m g).map (cyl v (t,z)) := by
  obtain ⟨e,b,c⟩ := fibre D F (iter (stage E m) m) v
  obtain ⟨f,h,hf⟩ := P.formula E (incl v) m g
  let w := J.e (cone v) (stage E m) m g
  have a : J.e F (stage E m) m f = (e w).1 := maps_ext fun z =>
    (J.natural F (cone v) (stage E m) m (incl v) g f hf z).trans (b w z).symm
  refine ⟨f,(e w).2.val,h,?_,(e w).2.property.2.1,(e w).2.property.2.2.1,
    (e w).2.property.2.2.2,c w⟩
  rw [a]
  exact (e w).2.property.1

/-- After aligning the degree, the map to the layer uses exactly the
latitude of the input on the cylinder, with the base sent to the axis. -/
lemma boundary_rep (E : Sectioned X) (v : Maps D F) (m : ℕ)
    (f : Maps (stage D.suspend m) (stage E m)) :
    ∃ g : Maps (stage (cone v) m) (stage E m),
      P.pre E (boundary v) (cls (D := D.suspend) (E := E) m f) =
        cls (D := cone v) (E := E) m g ∧
      (∀ z, (J.e (cone v) (stage E m) m g).map ((incl v).map z) =
        (iter (stage E m) m).sec (F.proj z)) ∧
      ∀ t z, (J.e (cone v) (stage E m) m g).map (cyl v (t,z)) =
        (J.e D.suspend (stage E m) m f).map (D.latitude (t,z)) := by
  obtain ⟨g,h,hg⟩ := P.formula E (boundary v) m f
  have e := J.natural (cone v) D.suspend (stage E m) m (boundary v) f g hg
  exact ⟨g,h,fun z => (e ((incl v).map z)).trans ((J.e D.suspend (stage E m) m f).based _),
    fun t z => e (cyl v (t,z))⟩


abbrev cellDisk (n : ℕ) := TopCat.of (ULift.{u} ↥(Disk n))

/-- Specialization to a characteristic disk, with both homotopies over the
disk so they can also be restricted along the attaching sphere. -/
theorem diskTransport {U : TopCat.{u}} (p : C(U,X)) (hp : Fibration p) (n : ℕ)
    (f : C(cellDisk.{u} n,X)) :
    ∃ x : X, let g : C(cellDisk.{u} n,X) := .const _ x
             ∃ (s : Square (pull p f) (pull p g)) (t : Square (pull p g) (pull p f)),
               s.base = .id _ ∧ t.base = .id _ ∧
               (t.total.comp s.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1) ∧
               (s.total.comp t.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1) := by
  let : ContractibleSpace ↥(Disk n) := Metric.contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace (cellDisk.{u} n) :=
    (Homeomorph.ulift : ULift.{u} ↥(Disk n) ≃ₜ ↥(Disk n)).contractibleSpace
  obtain ⟨x,⟨K⟩⟩ := (id_nullhomotopic (cellDisk.{u} n)).comp_right f
  obtain ⟨s,t,hs,ht,_,a,b⟩ := transport p hp (Y := cellDisk.{u} n) (f := f)
    (g := .const _ x) K
  exact ⟨x,s,t,hs,ht,a,b⟩

end IndexGeometry.TOP08.FibreSectionModel

namespace IndexGeometry.TOP08.FibreSectionModel
open FibreEvaluationSpec ThomFamily SectionModel Relative FibreCone SectionDegree
universe u
variable {X : TopCat.{u}} {D E F : Sectioned X} {A B : Set X}

theorem attachment : SectionModel.attachment.{u} := by
  intro X Z U V E a b r s A G f H _ hg _ hh h0 h1 ha hb
  let G' : C(I × Z,E.total) := ⟨fun z => G (z.1,a z.2),
    G.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
  obtain ⟨K,c,d,e,i,j⟩ := prism E (r.comp a) A H G' h1 hh (fun t z => hg t (a z)) ha hb
  exact ⟨K,c,fun t z => (d t z).trans (h0 z),e,i,j⟩

namespace Layer
set_option maxHeartbeats 1000000
def comp (f : Maps E F) (g : Maps D E) : Maps D F :=
  ⟨f.map.comp g.map,fun z => (f.over _).trans (g.over z),
   fun x => (congrArg f.map (g.based x)).trans (f.based x),fun _ h => h.elim⟩

def lat (D : Sectioned X) (t : I) (z : D.total) := D.latitude (t,z)
@[simp] lemma l0 (z : D.total) : lat D 0 z = D.suspend.sec (D.proj z) := Quot.sound (.left z)
@[simp] lemma l1 (z : D.total) : lat D 1 z = D.suspend.sec (D.proj z) := Quot.sound (.right z)
@[simp] lemma la (t : I) (x : X) : lat D t (D.sec x) = D.suspend.sec x := Quot.sound (.axis t x)
lemma lat_ind (D : Sectioned X) {p : D.suspend.total → Prop}
    (a : ∀ x, p (D.suspend.sec x)) (b : ∀ t z, p (lat D t z)) : ∀ z, p z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x | ⟨t,z⟩
    · exact a x
    · exact b t z

variable (O : Operations.{u}) (P : Precomposition O)
lemma lift_comp (f : Maps E F) (g : Maps D E) (n : ℕ) (z : (stage D n).total) :
    (O.liftMap (comp f g) n).map z = (O.liftMap f n).map ((O.liftMap g n).map z) := by
  induction n with
  | zero => rw [O.start,O.start,O.start]; rfl
  | succ n ih =>
    revert z
    apply lat_ind
    · intro x
      exact ((O.liftMap _ _).based x).trans ((congrArg (O.liftMap f _).map
        ((O.liftMap g _).based x)).trans ((O.liftMap f _).based x)).symm
    · intro t z
      unfold lat
      exact (O.step (comp f g) n t z).trans ((congrArg (fun a => (stage F n).latitude (t,a)) (ih z)).trans ((congrArg (O.liftMap f (n+1)).map (O.step g n t z)).trans (O.step f n t _)).symm)

lemma pre_comp (T : Sectioned X) (f : Maps E F) (g : Maps D E) (x : ab O F T) :
    pull O P T (comp f g) x = pull O P T g (pull O P T f x) := by
  change Stable F T ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨m,a⟩ := x
    obtain ⟨b,hb,b'⟩ := P.formula T f m a
    obtain ⟨c,hc,c'⟩ := P.formula T g m b
    obtain ⟨d,hd,d'⟩ := P.formula T (comp f g) m a
    have e : d = c := maps_ext fun z => by rw [d',c',b',lift_comp]
    exact hd.trans ((congrArg (cls (D := D) (E := T) m) e).trans
      (hc.symm.trans (congrArg (P.pre T g) hb.symm)))

lemma pre_id (T : Sectioned X) (x : ab O D T) : pull O P T (ident D) x = x := by
  have h (m : ℕ) : ∀ z, (O.liftMap (ident D) m).map z = z := by
    induction m with
    | zero => rw [O.start]; exact fun _ => rfl
    | succ n ih =>
      apply lat_ind
      · exact (O.liftMap _ _).based
      · intro t z
        unfold lat
        exact (O.step (ident D) n t z).trans (congrArg (fun a => (stage D n).latitude (t,a)) (ih z))
  change Stable D T ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨m,a⟩ := x
    obtain ⟨b,hb,b'⟩ := P.formula T (ident D) m a
    have e : b = a := maps_ext fun z => by rw [b',h]
    subst b
    exact hb

def descend {R : Type u} [TopologicalSpace R] {r : R → R → Prop}
    {Y : Type u} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z]
    (f : C(Z × R,Y)) (h : ∀ t a b, r a b → f (t,a) = f (t,b)) :
    C(Z × Quot r,Y) :=
  let g := (f.comp (⟨Prod.swap,continuous_swap⟩ : C(R × Z,Z × R))).curry
  let k : C(Quot r,C(Z,Y)) := ⟨Quot.lift g (fun a b e => ContinuousMap.ext fun t => h t a b e),
    continuous_quot_lift _ g.continuous⟩
  k.uncurry.comp ⟨Prod.swap,continuous_swap⟩

def sumMap {U V Y : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Y]
    {Z : Type} [TopologicalSpace Z] (f : C(Z × U,Y)) (g : C(Z × V,Y)) :
    C(Z × (U ⊕ V),Y) :=
  ⟨fun z => z.2.elim (fun a => f (z.1,a)) (fun b => g (z.1,b)),
   ((continuous_sumElim.mpr ⟨f.continuous,g.continuous⟩).comp
     Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩

lemma upTrack {f g : Maps D E} (h : Track f g) (n : ℕ) :
    Track (O.liftMap f n) (O.liftMap g n) := by
  induction n with
  | zero => rwa [O.start,O.start]
  | succ n ih =>
    obtain ⟨H,a,b,c,d,_⟩ := ih
    let U := stage D n
    let V := stage E n
    let k : C(I × I × U.total,V.suspend.total) :=
      ⟨fun z => lat V z.2.1 (H (z.1,z.2.2)), V.latitude.continuous.comp
        (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
    let K := descend (r := U.SuspRel) (sumMap (V.suspend.sec.comp (⟨Prod.snd,continuous_snd⟩ : C(I × X,X))) k) (by
      intro s _ _ e
      cases e with
      | left z => exact (l0 (H (s,z))).trans (congrArg V.suspend.sec (c s z))
      | right z => exact (l1 (H (s,z))).trans (congrArg V.suspend.sec (c s z))
      | axis t x => exact (congrArg (lat V t) (d s x)).trans (la t x))
    refine ⟨K,lat_ind U (fun x => ((O.liftMap f (n+1)).based x).symm) ?_,
      lat_ind U (fun x => ((O.liftMap g (n+1)).based x).symm) ?_,fun s =>
        lat_ind U (fun _ => rfl) (fun _ z => c s z),fun _ _ => rfl,fun _ _ e => e.elim⟩
    · exact fun t z => (congrArg (lat V t) (a z)).trans (O.step f n t z).symm
    · exact fun t z => (congrArg (lat V t) (b z)).trans (O.step g n t z).symm

lemma pre_track (T : Sectioned X) {f g : Maps D E} (h : Track f g) (x : ab O E T) :
    pull O P T f x = pull O P T g x := by
  change Stable E T ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨m,a⟩ := x
    obtain ⟨b,hb,b'⟩ := P.formula T f m a
    obtain ⟨c,hc,c'⟩ := P.formula T g m a
    obtain ⟨H,i,j,k,l,_⟩ := upTrack O h m
    exact hb.trans ((Quot.sound (Move.track (f := b) (g := c)
      ⟨a.map.comp H,fun z => (congrArg a.map (i z)).trans (b' z).symm,
        fun z => (congrArg a.map (j z)).trans (c' z).symm,
        fun s z => (a.over _).trans (k s z),
        fun s z => (congrArg a.map (l s z)).trans (a.based z),fun _ _ e => e.elim⟩)).trans hc.symm)


lemma trComp {f g : Maps D E} (h : Track f g) {U : Sectioned X}
    (l : Maps E F) (r : Maps U D) : Track (comp l (comp f r)) (comp l (comp g r)) := by
  obtain ⟨H,a,b,c,d,_⟩ := h
  refine ⟨⟨fun z => l.map (H (z.1,r.map z.2)),l.map.continuous.comp
    (H.continuous.comp (continuous_fst.prodMk (r.map.continuous.comp continuous_snd)))⟩,
    fun z => congrArg l.map (a _),fun z => congrArg l.map (b _),
    fun t z => (l.over _).trans ((c _ _).trans (r.over z)),?_,fun _ _ e => e.elim⟩
  intro t x
  change l.map (H (t,r.map (U.sec x))) = _
  rw [r.based,d,l.based]

lemma trJoin {f g k : Maps D E} (h : Track f g) (i : Track g k) : Track f k := by
  obtain ⟨H,a,b,c,d,_⟩ := h
  obtain ⟨G,e,j,l,m,_⟩ := i
  obtain ⟨V,_,p,q,r⟩ := join H G (fun z => (b z).trans (e z).symm)
  refine ⟨⟨fun z => V (1,z),V.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => (p 1 z).trans (a z),fun z => (q 1 z).trans (j z),?_,?_,fun _ _ e => e.elim⟩
  · intro t z
    rcases r 1 t z with ⟨s,h⟩|⟨s,h⟩
    · exact (congrArg E.proj h).trans (c s z)
    · exact (congrArg E.proj h).trans (l s z)
  · intro t x
    rcases r 1 t (D.sec x) with ⟨s,h⟩|⟨s,h⟩
    · exact h.trans (d s x)
    · exact h.trans (m s x)

variable (v : Maps D E)
lemma cBot (z : D.total) : cyl v (0,z) = (incl v).map (v.map z) := Quot.sound (.bottom z)
lemma cTop (z : D.total) : cyl v (1,z) = (cone v).sec (D.proj z) := Quot.sound (.top z)
lemma cAxis (t : I) (x : X) : cyl v (t,D.sec x) = (cone v).sec x := Quot.sound (.axis t x)

lemma cone_ind {p : (cone v).total → Prop} (a : ∀ z, p ((incl v).map z))
    (b : ∀ t z, p (cyl v (t,z))) : ∀ z, p z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x | ⟨t,z⟩
    · exact a x
    · exact b t z

def fromLat (D F : Sectioned X) (k : C(I × D.total,F.total))
    (a : ∀ z, k (0,z) = F.sec (D.proj z)) (b : ∀ z, k (1,z) = F.sec (D.proj z))
    (c : ∀ t x, k (t,D.sec x) = F.sec x) (d : ∀ t z, F.proj (k (t,z)) = D.proj z) :
    Maps D.suspend F := by
  refine ⟨⟨Quot.lift (Sum.elim F.sec k) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨F.sec.continuous,k.continuous⟩)⟩,?_,fun _ => rfl,fun _ e => e.elim⟩
  · intro _ _ e
    cases e with
    | left z => exact a z
    | right z => exact b z
    | axis t x => exact c t x
  · exact lat_ind D F.law d

def fromCone (b : Maps E F) (k : C(I × D.total,F.total))
    (a : ∀ z, k (0,z) = b.map (v.map z)) (e : ∀ z, k (1,z) = F.sec (D.proj z))
    (c : ∀ t x, k (t,D.sec x) = F.sec x) (d : ∀ t z, F.proj (k (t,z)) = D.proj z) :
    Maps (cone v) F := by
  refine ⟨⟨Quot.lift (Sum.elim b.map k) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨b.map.continuous,k.continuous⟩)⟩,?_,b.based,fun _ e => e.elim⟩
  · intro _ _ r
    cases r with
    | bottom z => exact a z
    | top z => exact (e z).trans (b.based _).symm
    | axis t x => exact (c t x).trans (b.based _).symm
  · exact cone_ind v b.over d


variable (w : Maps D.suspend E.suspend) (hw : Raises v w)
include hw in
lemma interchange :
    ∃ (a : Maps (cone v).suspend (cone w)) (b : Maps (cone w) (cone v).suspend),
      (∀ s z, a.map (lat (cone v) s ((incl v).map z)) = (incl w).map (lat E s z)) ∧
      (∀ s t z, a.map (lat (cone v) s (cyl v (t,z))) = cyl w (t,lat D s z)) ∧
      (∀ s z, b.map ((incl w).map (lat E s z)) = lat (cone v) s ((incl v).map z)) ∧
      (∀ s t z, b.map (cyl w (t,lat D s z)) = lat (cone v) s (cyl v (t,z))) := by
  let p : C(I × E.total,(cone w).total) := (incl w).map.comp E.latitude
  let q : C(I × I × D.total,(cone w).total) := ⟨fun z => cyl w (z.2.1,lat D z.1 z.2.2),
    (cyl w).continuous.comp (continuous_snd.fst.prodMk
      (D.latitude.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let K := descend (r := FibreCone.Rel v) (sumMap p q) (by
    intro s _ _ e
    cases e with
    | bottom z => exact (cBot w (lat D s z)).trans (congrArg (incl w).map (hw s z))
    | top z => exact (cTop w (lat D s z)).trans (congrArg (incl w).map (la s _)).symm
    | axis t x => exact ((congrArg (fun u => cyl w (t,u)) (la (D := D) s x)).trans
        (cAxis w t x)).trans (congrArg (incl w).map (la s _)).symm)
  let a := fromLat (cone v) (cone w) K
    (cone_ind v (fun z => congrArg (incl w).map (l0 z))
      (fun t z => (congrArg (fun u => cyl w (t,u)) (l0 z)).trans (cAxis w t _)))
    (cone_ind v (fun z => congrArg (incl w).map (l1 z))
      (fun t z => (congrArg (fun u => cyl w (t,u)) (l1 z)).trans (cAxis w t _)))
    (fun t x => congrArg (incl w).map (la t x))
    (fun t => cone_ind v (fun _ => rfl) (fun _ _ => rfl))
  let b₀ := fromLat E (cone v).suspend
    ⟨fun z => lat (cone v) z.1 ((incl v).map z.2),
      (cone v).latitude.continuous.comp (continuous_fst.prodMk
        ((incl v).map.continuous.comp continuous_snd))⟩
    (fun z => l0 ((incl v).map z)) (fun z => l1 ((incl v).map z))
    (fun t x => la t x) (fun _ _ => rfl)
  let g : C(I × X,(cone v).suspend.total) :=
    ⟨fun z => (cone v).suspend.sec z.2,(cone v).suspend.sec.continuous.comp continuous_snd⟩
  let f : C(I × I × D.total,(cone v).suspend.total) :=
    ⟨fun z => lat (cone v) z.2.1 (cyl v (z.1,z.2.2)),
     (cone v).latitude.continuous.comp (continuous_snd.fst.prodMk
       ((cyl v).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let H := descend (r := D.SuspRel) (sumMap g f) (by
    intro t _ _ e
    cases e with
    | left z => exact l0 (cyl v (t,z))
    | right z => exact l1 (cyl v (t,z))
    | axis s x => exact (congrArg (lat (cone v) s) (cAxis v t x)).trans (la s x))
  let b := fromCone w b₀ H (lat_ind D (fun x => (congrArg b₀.map (w.based x)).symm)
    (fun s z => (congrArg (lat (cone v) s) (cBot v z)).trans (congrArg b₀.map (hw s z)).symm))
    (lat_ind D (fun _ => rfl) (fun s z =>
      (congrArg (lat (cone v) s) (cTop v z)).trans (la s _)))
    (fun _ _ => rfl) (fun _ => lat_ind D (fun _ => rfl) (fun _ _ => rfl))
  exact ⟨a,b,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩


lemma swapLat (D : Sectioned X) :
    ∃ s : Maps D.suspend.suspend D.suspend.suspend,
      ∀ t u z, s.map (lat _ t (lat D u z)) = lat _ u (lat D t z) := by
  let g : C(I × X,D.suspend.suspend.total) :=
    ⟨fun z => D.suspend.suspend.sec z.2,D.suspend.suspend.sec.continuous.comp continuous_snd⟩
  let f : C(I × I × D.total,D.suspend.suspend.total) :=
    ⟨fun z => lat D.suspend z.2.1 (lat D z.1 z.2.2),
     D.suspend.latitude.continuous.comp (continuous_snd.fst.prodMk
       (D.latitude.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let H := descend (r := D.SuspRel) (sumMap g f) (by
    intro t _ _ e
    cases e with
    | left z => exact l0 (lat D t z)
    | right z => exact l1 (lat D t z)
    | axis s x => exact (congrArg (lat D.suspend s) (la t x)).trans (la s x))
  exact ⟨fromLat _ _ H
    (lat_ind D (fun _ => rfl) (fun s z => (congrArg (lat D.suspend s) (l0 z)).trans (la s _)))
    (lat_ind D (fun _ => rfl) (fun s z => (congrArg (lat D.suspend s) (l1 z)).trans (la s _)))
    (fun _ _ => rfl) (fun _ => lat_ind D (fun _ => rfl) (fun _ _ => rfl)),fun _ _ _ => rfl⟩

def up (f : Maps D E) : Maps D.suspend E.suspend := O.liftMap f 1
lemma upLat (f : Maps D E) (t : I) (z : D.total) :
    (up O f).map (lat D t z) = lat E t (f.map z) := by
  have e := O.step f 0 t z
  rw [O.start] at e
  exact e

lemma upComp (f : Maps E F) (g : Maps D E) :
    up O (comp f g) = comp (up O f) (up O g) := maps_ext (lift_comp O f g 1)
lemma upId (D : Sectioned X) : up O (ident D) = ident D.suspend :=
  maps_ext (lat_ind D (up O (ident D)).based (upLat O (ident D)))

structure Model (O : Operations.{u}) {D E F : Sectioned X} (v : Maps D E) (r : Maps F D) where
  out : Maps (cone v) F.suspend
  back : Maps F.suspend (cone v)
  left : Track (ident _) (comp back out)
  right : Track (ident _) (comp out back)
  triangle : Track (boundary v) (comp (up O r) out)


lemma upTr {f g : Maps D E} (h : Track f g) : Track (up O f) (up O g) := upTrack O h 1
lemma dblExt {f g : Maps D.suspend.suspend E}
    (h : ∀ t s z, f.map (lat _ t (lat D s z)) = g.map (lat _ t (lat D s z))) : f = g :=
  maps_ext (lat_ind _ (fun x => (f.based x).trans (g.based x).symm)
    (fun t => lat_ind D (fun x => by rw [la,f.based,g.based]) (h t)))

variable {v w}
lemma raiseModel {r : Maps F D} {r' : Maps F.suspend D.suspend}
    (hv : Raises v w) (hr : Raises r r') (M : Model O v r) :
    ∃ N : Model O w r', ∀ s z, N.out.map ((incl w).map (lat E s z)) =
      ((swapLat F).choose).map (lat F.suspend s (M.out.map ((incl v).map z))) := by
  obtain ⟨a,b,a₁,a₂,b₁,b₂⟩ := interchange v w hv
  let S := (swapLat F).choose
  have hs := (swapLat F).choose_spec
  let T := (swapLat D).choose
  have ht := (swapLat D).choose_spec
  have ba : comp b a = ident _ := by
    apply maps_ext
    apply lat_ind
    · exact (comp b a).based
    intro s
    apply cone_ind
    · intro z
      exact (congrArg b.map (a₁ s z)).trans (b₁ s z)
    · intro t z
      exact (congrArg b.map (a₂ s t z)).trans (b₂ s t z)
  have ab' : comp a b = ident _ := by
    apply maps_ext
    apply cone_ind
    · apply lat_ind
      · exact (comp a b).based
      · intro s z
        exact (congrArg a.map (b₁ s z)).trans (a₁ s z)
    intro t
    apply lat_ind
    · intro x
      rw [cAxis]
      exact (comp a b).based x
    · intro s z
      exact (congrArg a.map (b₂ s t z)).trans (a₂ s t z)
  have ss : comp S S = ident _ :=
    dblExt fun t s z => (congrArg S.map (hs t s z)).trans (hs s t z)
  have bd : comp T (comp (up O (boundary v)) b) = boundary w := by
    apply maps_ext
    apply cone_ind
    · apply lat_ind
      · exact fun x => ((comp T (comp (up O (boundary v)) b)).based x).trans
          ((boundary w).based x).symm
      · intro s z
        change T.map ((up O (boundary v)).map (b.map ((incl w).map (lat E s z)))) =
          D.suspend.suspend.sec (E.proj z)
        rw [b₁,upLat]
        exact (congrArg T.map (la (D := D.suspend) s (E.proj z))).trans (T.based _)
    intro t
    apply lat_ind
    · intro x
      rw [cAxis]
      exact ((comp T (comp (up O (boundary v)) b)).based x).trans ((boundary w).based x).symm
    · intro s z
      change T.map ((up O (boundary v)).map (b.map (cyl w (t,lat D s z)))) = _
      rw [b₂,upLat]
      exact ht s t z
  have sq : comp T (up O (up O r)) = comp (up O r') S := by
    apply dblExt
    intro t s z
    change T.map ((up O (up O r)).map (lat _ t (lat F s z))) =
      (up O r').map (S.map (lat _ t (lat F s z)))
    change ∀ t u z, S.map (lat _ t (lat F u z)) = lat _ u (lat F t z) at hs
    rw [upLat,upLat,hs,upLat]
    exact (ht t s _).trans (congrArg (lat D.suspend s) (hr t z).symm)
  let out := comp S (comp (up O M.out) b)
  let back := comp a (comp (up O M.back) S)
  refine ⟨⟨out,back,?_,?_,?_⟩,?_⟩
  · have e := upTr O M.left
    rw [upId,upComp] at e
    have q := trComp e a b
    change Track (comp a b) _ at q
    rw [ab'] at q
    have k : comp back out = comp a (comp (comp (up O M.back) (comp (comp S S)
        (up O M.out))) b) := rfl
    rw [k,ss]
    exact q
  · have e := upTr O M.right
    rw [upId,upComp] at e
    have q := trComp e S S
    change Track (comp S S) _ at q
    rw [ss] at q
    have k : comp out back = comp S (comp (comp (up O M.out) (comp (comp b a)
        (up O M.back))) S) := rfl
    rw [k,ba]
    exact q
  · have e := upTr O M.triangle
    rw [upComp] at e
    have q := trComp e T b
    rw [bd] at q
    change Track _ (comp (comp T (up O (up O r))) (comp (up O M.out) b)) at q
    rw [sq] at q
    exact q
  · intro s z
    exact congrArg S.map ((congrArg (up O M.out).map (b₁ s z)).trans (upLat O M.out _ _))


lemma lift_succ (f : Maps D E) (n : ℕ) : O.liftMap f (n+1) = up O (O.liftMap f n) :=
  maps_ext (lat_ind (stage D n)
    (fun x => ((O.liftMap f (n+1)).based x).trans ((up O _).based x).symm)
    (fun t z => (O.step f n t z).trans (upLat O _ t z).symm))

lemma renameUp {D' E' : Sectioned X} (a : D = D') (b : E = E') (v : Maps D E) :
    renameMap (congrArg Sectioned.suspend a) (congrArg Sectioned.suspend b) (up O v) =
      up O (renameMap a b v) := by subst D' E'; rfl

lemma tailLift (f : Maps D E) (n : ℕ) :
    renameMap (tail_eq D n) (tail_eq E n) (O.liftMap (up O f) n) = O.liftMap f (n+1) := by
  induction n with
  | zero => rw [O.start]; rfl
  | succ n ih =>
    rw [lift_succ O (up O f),lift_succ O f (n+1)]
    exact (renameUp O (tail_eq D n) (tail_eq E n) _).trans (congrArg (up O) ih)

lemma renameComp {D' E' F' : Sectioned X} (a : D = D') (b : E = E') (c : F = F')
    (f : Maps E F) (g : Maps D E) :
    renameMap a c (comp f g) = comp (renameMap b c f) (renameMap a b g) := by
  subst D' E' F'; rfl

lemma preCls (T : Sectioned X) (v : Maps D E) (n : ℕ) (f : Maps (stage E n) (stage T n)) :
    pull O P T v (cls (D := E) (E := T) n f) =
      cls (D := D) (E := T) n (comp f (O.liftMap v n)) := by
  obtain ⟨g,e,h⟩ := P.formula T v n f
  exact e.trans (congrArg (cls (D := D) (E := T) n) (maps_ext h))

variable (L : Cancellation O)
lemma naturalDrop (f : Maps D E) (x : ab O E.suspend F.suspend) :
    L.drop D F ∅ (pull O P F.suspend (up O f) x) = pull O P F f (L.drop E F ∅ x) := by
  change Stable E.suspend F.suspend ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨n,g⟩ := x
    change L.drop D F ∅ (pull O P F.suspend (up O f)
      (cls (D := E.suspend) (E := F.suspend) n g)) =
      pull O P F f (L.drop E F ∅ (cls (D := E.suspend) (E := F.suspend) n g))
    rw [preCls,L.formula,L.formula,preCls,renameComp (tail_eq D n) (tail_eq E n)
      (tail_eq F n),tailLift]

lemma naturalAlign (f : Maps D E) (T : Sectioned X) (a b c d : ℕ)
    (h : Step a b c d) (x : ab O (stage E a) (stage T b)) :
    align O L D T a b c d h (pull O P (stage T b) (O.liftMap f a) x) =
      pull O P (stage T d) (up O (O.liftMap f c)) (align O L E T a b c d h x) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold align
    split_ifs <;> try omega
    rw [lift_succ]
    rfl
  · unfold align
    split_ifs <;> try omega
    let : ∀ (U V : Sectioned X), AddCommGroup (Stable U V ∅) := fun U V => O.group U V ∅
    change (L.drop (stage D a) (stage T b) ∅).symm (pull O P (stage T b) (O.liftMap f a) x) = pull O P (stage T b).suspend (up O (O.liftMap f a)) ((L.drop (stage E a) (stage T b) ∅).symm x)
    apply (L.drop (stage D a) (stage T b) ∅).injective
    exact ((L.drop _ _ ∅).apply_symm_apply _).trans ((naturalDrop O P L (O.liftMap f a) ((L.drop (stage E a) (stage T b) ∅).symm x)).trans (congrArg (pull O P (stage T b) (O.liftMap f a)) ((L.drop _ _ ∅).apply_symm_apply x))).symm

def equivalence {r : Maps F D} (M : Model O v r) (T : Sectioned X) :
    ab O F.suspend T ≃+ ab O (cone v) T where
  toFun := pull O P T M.out
  invFun := pull O P T M.back
  map_add' := map_add _
  left_inv x := (pre_comp O P T M.out M.back x).symm.trans
    ((pre_track O P T M.right x).symm.trans (pre_id O P T x))
  right_inv x := (pre_comp O P T M.back M.out x).symm.trans
    ((pre_track O P T M.left x).symm.trans (pre_id O P T x))


lemma iterateModel {r : Maps F D} (M : Model O v r) (m : ℕ) :
    ∃ N : Model O (O.liftMap v m) (O.liftMap r m),
      ∀ (w : Word m) z t y, M.out.map ((incl v).map z) = lat F t y →
        N.out.map ((incl _).map (atWord E m w z)) = lat _ t (atWord F m w y) := by
  induction m with
  | zero =>
    rw [O.start,O.start]
    exact ⟨M,fun _ _ _ _ e => e⟩
  | succ m ih =>
    obtain ⟨N,e⟩ := ih
    obtain ⟨K,k⟩ := raiseModel O (O.step v m) (O.step r m) N
    refine ⟨K,?_⟩
    intro w z t y h
    exact (k w.1 (atWord E m w.2 z)).trans
      ((congrArg (fun a => (swapLat (stage F m)).choose.map (lat _ w.1 a))
        (e w.2 z t y h)).trans ((swapLat (stage F m)).choose_spec _ _ _))

lemma word_axis (D : Sectioned X) (m : ℕ) (w : Word m) (x : X) :
    atWord D m w (D.sec x) = (stage D m).sec x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (congrArg (lat (stage D m) w.1) (ih w.2)).trans (la _ _)

variable (D : Sectioned X) (h : A ⊆ B)
abbrev Cn := cone (change D h)
abbrev Loc := localObj D h

def res : Maps (Loc D h) (obj D A) := by
  let f : C(part D B,(obj D A).total) :=
    ⟨fun z => (includeBase D A).map z.val,(includeBase D A).map.continuous.comp continuous_subtype_val⟩
  refine ⟨⟨Quot.lift (Sum.elim (Sum.elim (obj D A).sec f) (cylinder D A)) ?_,
    continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨continuous_sumElim.mpr ⟨(obj D A).sec.continuous,f.continuous⟩,
        (cylinder D A).continuous⟩)⟩,?_,fun _ => rfl,fun _ e => e.elim⟩
  · intro _ _ e
    cases e with
    | based => rfl
    | bottom z => exact Quot.sound (.bottom z)
    | top z => exact Quot.sound (.top z)
    | axis t x => exact Quot.sound (.axis t x)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|z)|z
      · exact (obj D A).law x
      · rfl
      · rfl

lemma finish (M : Model O (change D h) (res D h))
    (base : ∀ z, M.out.map ((incl _).map ((includeBase D B).map z)) =
      (Loc D h).suspend.sec (D.proj z))
    (disk : ∀ t z, M.out.map ((incl _).map (cylinder D B (t,z))) =
      lat _ (unitInterval.symm t) (piece D h z)) (E : Sectioned X) (n : ℤ) :
    Nonempty (Comparison O P L D E h n) := by
  let c := (-(n+1)).toNat
  let T := stage E (n+1).toNat
  obtain ⟨N,e⟩ := iterateModel O M c
  let d := comp N.out (incl (O.liftMap (change D h) c))
  let iso := (align O L (Loc D h) E _ _ _ _ (indices n)).trans (equivalence O P N T)
  refine ⟨⟨res D h,fun _ => rfl,fun _ _ => rfl,d,?_,fun w t z => e w _ _ _ (disk t z),
    iso,?_,fun x => (pre_comp O P T N.out _ _).symm⟩⟩
  · intro w z
    have a := e w ((includeBase D B).map z) 0 ((Loc D h).sec (D.proj z))
      ((base z).trans (la _ _).symm)
    rw [word_axis,la] at a
    exact a
  · intro x
    let y := align O L (obj D A) E _ _ _ _ (indices n) x
    change pull O P T N.out (align O L (Loc D h) E _ _ _ _ (indices n)
      (pull O P _ (O.liftMap (res D h) _) x)) = pull O P T (boundary _) y
    refine (congrArg (pull O P T N.out) (naturalAlign O P L (res D h) E _ _ _ _ (indices n) x)).trans ?_
    exact (pre_comp O P T _ _ y).symm.trans (pre_track O P T N.triangle y).symm


def glob (t : I) (z : D.total) := cyl (change D h) (t,(includeBase D A).map z)
def disk (s : I) (z : part D B) := (incl (change D h)).map (cylinder D B (s,z))
def sq (t s : I) (z : part D A) := cyl (change D h) (t,cylinder D A (s,z))
def emb (z : part D A) : part D B := ⟨z.val,h z.property⟩
def ii (A : Set X) (z : D.total) := (includeBase D A).map z
def cc (A : Set X) (s : I) (z : part D A) := cylinder D A (s,z)
lemma cc0 (A : Set X) (z : part D A) : cc D A 0 z = ii D A z.val := Quot.sound (.bottom z)
lemma cc1 (A : Set X) (z : part D A) : cc D A 1 z = (obj D A).sec (D.proj z.val) := Quot.sound (.top z)
lemma cca (A : Set X) (t : I) (x : A) : cc D A t (axisPoint D A x) = (obj D A).sec x.val :=
  Quot.sound (.axis t x)

lemma g1 (z : D.total) : glob D h 1 z = (Cn D h).sec (D.proj z) := cTop _ _
lemma ga (s : I) (x : X) : glob D h s (D.sec x) = (Cn D h).sec x := cAxis _ _ _
lemma d0 (z : part D B) : disk D h 0 z = glob D h 0 z.val :=
  (congrArg (incl (change D h)).map (cc0 D B z)).trans (cBot _ ((includeBase D A).map z.val)).symm
lemma d1 (z : part D B) : disk D h 1 z = (Cn D h).sec (D.proj z.val) :=
  congrArg (incl (change D h)).map (cc1 D B z)
lemma da (s : I) (x : B) : disk D h s (axisPoint D B x) = (Cn D h).sec x.val :=
  congrArg (incl (change D h)).map (cca D B s x)
lemma s0 (s : I) (z : part D A) : sq D h 0 s z = disk D h s (emb D h z) := cBot _ _
lemma s1 (s : I) (z : part D A) : sq D h 1 s z = (Cn D h).sec (D.proj z.val) := cTop _ _
lemma q0 (t : I) (z : part D A) : sq D h t 0 z = glob D h t z.val :=
  congrArg (fun u => cyl (change D h) (t,u)) (cc0 D A z)
lemma q1 (t : I) (z : part D A) : sq D h t 1 z = (Cn D h).sec (D.proj z.val) :=
  (congrArg (fun u => cyl (change D h) (t,u)) (cc1 D A z)).trans (cAxis _ _ _)
lemma qa (t s : I) (x : A) : sq D h t s (axisPoint D A x) = (Cn D h).sec x.val :=
  (congrArg (fun u => cyl (change D h) (t,u)) (cca D A s x)).trans (cAxis _ _ _)

lemma obj_ind (A : Set X) {p : (obj D A).total → Prop}
    (a : ∀ z, p (ii D A z)) (b : ∀ t z, p (cc D A t z)) : ∀ z, p z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x | ⟨t,z⟩
    · exact a x
    · exact b t z

lemma cn_ind {p : (Cn D h).total → Prop}
    (g : ∀ t z, p (glob D h t z)) (b : ∀ s z, p (disk D h s z))
    (a : ∀ t s z, p (sq D h t s z)) : ∀ z, p z :=
  cone_ind _ (obj_ind D B (fun z => (cBot (change D h) (ii D A z)) ▸ g 0 z) b)
    (fun t => obj_ind D A (g t) (a t))

structure Fill (E : Sectioned X) where
  G : I → I → D.total → E.total
  Bc : I → I → part D B → E.total
  Q : I → I → I → part D A → E.total
  cg : Continuous (fun z : I × I × D.total => G z.1 z.2.1 z.2.2)
  cb : Continuous (fun z : I × I × part D B => Bc z.1 z.2.1 z.2.2)
  cq : Continuous (fun z : (I × I) × I × part D A => Q z.1.1 z.1.2 z.2.1 z.2.2)
  og : ∀ r t z, E.proj (G r t z) = D.proj z
  ob : ∀ r s z, E.proj (Bc r s z) = D.proj z.val
  oq : ∀ r t s z, E.proj (Q r t s z) = D.proj z.val
  gt : ∀ r z, G r 1 z = E.sec (D.proj z)
  gx : ∀ r t x, G r t (D.sec x) = E.sec x
  bb : ∀ r z, Bc r 0 z = G r 0 z.val
  bt : ∀ r z, Bc r 1 z = E.sec (D.proj z.val)
  bx : ∀ r s x, Bc r s (axisPoint D B x) = E.sec x.val
  qb : ∀ r t z, Q r t 0 z = G r t z.val
  qt : ∀ r t z, Q r t 1 z = E.sec (D.proj z.val)
  qx : ∀ r t s x, Q r t s (axisPoint D A x) = E.sec x.val
  ql : ∀ r s z, Q r 0 s z = Bc r s (emb D h z)
  qr : ∀ r s z, Q r 1 s z = E.sec (D.proj z.val)


variable {D h}
namespace Fill
variable (f : Fill D h E)

def family : C(I × (Cn D h).total,E.total) := by
  let b₀ : C(I × D.total,E.total) := ⟨fun z => f.G z.1 0 z.2,
    f.cg.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  let b := descend (r := Relative.Rel D B) (sumMap b₀ ⟨_,f.cb⟩) (by
    intro r _ _ e
    cases e with
    | bottom z => exact f.bb r z
    | top z => exact (f.bt r z).trans (f.gx r 0 _).symm
    | axis s x => exact (f.bx r s x).trans (f.gx r 0 _).symm)
  let g : C((I × I) × D.total,E.total) := ⟨fun z => f.G z.1.1 z.1.2 z.2,
    f.cg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))⟩
  let q := descend (r := Relative.Rel D A) (sumMap g ⟨_,f.cq⟩) (by
    intro r _ _ e
    cases e with
    | bottom z => exact f.qb r.1 r.2 z
    | top z => exact (f.qt r.1 r.2 z).trans (f.gx r.1 r.2 _).symm
    | axis s x => exact (f.qx r.1 r.2 s x).trans (f.gx r.1 r.2 _).symm)
  let a : C(I × I × (obj D A).total,E.total) := ⟨fun z => q ((z.1,z.2.1),z.2.2),
    q.continuous.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩
  refine descend (r := FibreCone.Rel (change D h)) (sumMap b a) ?_
  intro r _ _ e
  cases e with
  | bottom z =>
    exact obj_ind D A (p := fun z => a (r,0,z) = b (r,(change D h).map z))
      (fun _ => rfl) (f.ql r) z
  | top z =>
    exact obj_ind D A (p := fun z => a (r,1,z) = b (r,(obj D B).sec ((obj D A).proj z)))
      (fun z => (f.gt r z).trans (f.gx r 0 _).symm)
      (fun s z => (f.qr r s z).trans (f.gx r 0 _).symm) z
  | axis t x => exact (f.gx r t x).trans (f.gx r 0 x).symm

def atTime (r : I) : Maps (Cn D h) E :=
  ⟨⟨fun z => f.family (r,z),f.family.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    cn_ind D h (f.og r) (f.ob r) (f.oq r),f.gx r 0,fun _ e => e.elim⟩
lemma track : Track (f.atTime 0) (f.atTime 1) :=
  ⟨f.family,fun _ => rfl,fun _ => rfl,fun t => (f.atTime t).over,
    fun t => (f.atTime t).based,fun _ _ e => e.elim⟩

lemma endpoints {a b : Maps (Cn D h) E}
    (g : ∀ t z, f.G 0 t z = a.map (glob D h t z))
    (i : ∀ s z, f.Bc 0 s z = a.map (disk D h s z))
    (j : ∀ t s z, f.Q 0 t s z = a.map (sq D h t s z))
    (k : ∀ t z, f.G 1 t z = b.map (glob D h t z))
    (l : ∀ s z, f.Bc 1 s z = b.map (disk D h s z))
    (m : ∀ t s z, f.Q 1 t s z = b.map (sq D h t s z)) : Track a b := by
  have x : f.atTime 0 = a := maps_ext (cn_ind D h g i j)
  have y : f.atTime 1 = b := maps_ext (cn_ind D h k l m)
  rw [← x,← y]
  exact f.track
end Fill


variable (D h)
local notation "rev" => unitInterval.symm

lemma piece_axis (x : B) : piece D h (axisPoint D B x) = (Loc D h).sec x.val :=
  Quot.sound (.based x)
lemma edge_axis (s : I) (x : A) : edge D h (s,axisPoint D A x) = (Loc D h).sec x.val :=
  Quot.sound (.axis s x)
lemma edge0 (z : part D A) : edge D h (0,z) = piece D h (emb D h z) :=
  Quot.sound (.bottom z)
lemma edge1 (z : part D A) : edge D h (1,z) = (Loc D h).sec (D.proj z.val) :=
  Quot.sound (.top z)

def projectionFill : Fill D h (Loc D h).suspend where
  G _ _ z := (Loc D h).suspend.sec (D.proj z)
  Bc _ s z := lat _ (rev s) (piece D h z)
  Q _ t s z := lat _ (rev s) (edge D h (t,z))
  cg := (Loc D h).suspend.sec.continuous.comp (D.proj.continuous.comp continuous_snd.snd)
  cb := (Loc D h).latitude.continuous.comp ((unitInterval.continuous_symm.comp
    continuous_snd.fst).prodMk ((piece D h).continuous.comp continuous_snd.snd))
  cq := (Loc D h).latitude.continuous.comp ((unitInterval.continuous_symm.comp
    continuous_snd.fst).prodMk ((edge D h).continuous.comp
      (continuous_fst.snd.prodMk continuous_snd.snd)))
  og _ _ _ := rfl
  ob _ _ _ := rfl
  oq _ _ _ _ := rfl
  gt _ _ := rfl
  gx _ _ x := congrArg _ (D.law x)
  bb _ z := by rw [unitInterval.symm_zero]; exact l1 _
  bt _ z := by rw [unitInterval.symm_one]; exact l0 _
  bx _ s x := by rw [piece_axis,la]
  qb _ _ z := by rw [unitInterval.symm_zero]; exact l1 _
  qt _ _ z := by rw [unitInterval.symm_one]; exact l0 _
  qx _ _ _ x := by rw [edge_axis,la]
  ql _ _ z := by rw [edge0]
  qr _ _ z := by rw [edge1,la]

def π := (projectionFill D h).atTime 0
lemma πg (t : I) (z : D.total) : (π D h).map (glob D h t z) =
    (Loc D h).suspend.sec (D.proj z) := rfl
lemma πb (s : I) (z : part D B) : (π D h).map (disk D h s z) =
    lat _ (rev s) (piece D h z) := rfl
lemma πq (t s : I) (z : part D A) : (π D h).map (sq D h t s z) =
    lat _ (rev s) (edge D h (t,z)) := rfl

lemma loc_ind {p : (Loc D h).total → Prop}
    (a : ∀ x, p ((Loc D h).sec x)) (b : ∀ z, p (piece D h z))
    (c : ∀ t z, p (edge D h (t,z))) : ∀ z, p z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|z)|⟨t,z⟩
    · exact a x
    · exact b z
    · exact c t z

lemma factor (f : Fill D h E) (zero : ∀ t z, f.G 1 t z = E.sec (D.proj z)) :
    ∃ b : Maps (Loc D h).suspend E, comp b (π D h) = f.atTime 1 := by
  let a : C(I × X,E.total) := ⟨fun z => E.sec z.2,E.sec.continuous.comp continuous_snd⟩
  let b : C(I × part D B,E.total) := ⟨fun z => f.Bc 1 (rev z.1) z.2,
    f.cb.comp (continuous_const.prodMk ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd))⟩
  let c : C(I × I × part D A,E.total) := ⟨fun z => f.Q 1 z.2.1 (rev z.1) z.2.2,
    f.cq.comp ((continuous_const.prodMk continuous_snd.fst).prodMk
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd.snd))⟩
  let k := descend (r := LocalRel D h) (sumMap (sumMap a b) c) (by
    intro s _ _ e
    cases e with
    | based x => exact f.bx 1 _ x
    | bottom z => exact f.ql 1 _ z
    | top z => exact f.qr 1 _ z
    | axis t x => exact f.qx 1 _ _ x)
  let u := fromLat (Loc D h) E k
    (loc_ind D h (fun _ => rfl) (fun z => by
      change f.Bc 1 (rev 0) z = _
      rw [unitInterval.symm_zero]; exact f.bt _ _)
      (fun t z => by
        change f.Q 1 t (rev 0) z = _
        rw [unitInterval.symm_zero]; exact f.qt _ _ _))
    (loc_ind D h (fun _ => rfl) (fun z => by
      change f.Bc 1 (rev 1) z = _
      rw [unitInterval.symm_one,f.bb,zero]; rfl)
      (fun t z => by
        change f.Q 1 t (rev 1) z = _
        rw [unitInterval.symm_one,f.qb,zero]; rfl))
    (fun _ _ => rfl) (fun s => loc_ind D h E.law (f.ob 1 (rev s)) (fun t => f.oq 1 t (rev s)))
  refine ⟨u,maps_ext (cn_ind D h (fun t z => (zero t z).symm) ?_ ?_)⟩
  · intro s z
    exact congrArg (fun i => f.Bc 1 i z) (unitInterval.symm_symm s)
  · intro t s z
    exact congrArg (fun i => f.Q 1 t i z) (unitInterval.symm_symm s)


def diff (r s : I) := (s : ℝ) * (1 + r) - r
def pos (r s : I) := clip (diff r s)
def neg (r s : I) := clip (-diff r s)
lemma low (x : ℝ) (hx : x ≤ 0) : clip x = 0 := by
  exact Subtype.ext (by change max 0 (min 1 x) = (0 : ℝ); rw [max_eq_left (le_trans (min_le_right _ _) hx)])
lemma pos_neg (r s : I) : pos r s = 0 ∨ neg r s = 0 :=
  (le_total (diff r s) 0).imp (low _) (fun e => low _ (neg_nonpos.mpr e))
@[simp] lemma p0 (s : I) : pos 0 s = s := by simp [pos,diff,clip_val]
@[simp] lemma n0 (s : I) : neg 0 s = 0 := by
  apply low
  simp [diff,s.property.1]
@[simp] lemma pz (r : I) : pos r 0 = 0 := by
  apply low
  simp [diff,r.property.1]
@[simp] lemma nz (r : I) : neg r 0 = r := by simp [neg,diff,clip_val]
@[simp] lemma po (r : I) : pos r 1 = 1 := by simp [pos,diff,c1]
@[simp] lemma no (r : I) : neg r 1 = 0 := by
  apply low
  simp [diff]
@[simp] lemma mx0 (r : I) : max r 0 = r := max_eq_left r.property.1
@[simp] lemma mx1 (r : I) : max r 1 = 1 := max_eq_right r.property.2
@[simp] lemma mn0 (r : I) : min r 0 = 0 := min_eq_right r.property.1
@[simp] lemma mn1 (r : I) : min r 1 = r := min_eq_left r.property.2
@[simp] lemma xm0 (r : I) : max 0 r = r := max_eq_right r.property.1
@[simp] lemma xm1 (r : I) : max 1 r = 1 := max_eq_left r.property.2
@[simp] lemma nm0 (r : I) : min 0 r = 0 := min_eq_left r.property.1
@[simp] lemma nm1 (r : I) : min 1 r = r := min_eq_right r.property.2

@[fun_prop] lemma cdiff {Y : Type u} [TopologicalSpace Y] {f g : Y → I}
    (a : Continuous f) (b : Continuous g) : Continuous fun z => diff (f z) (g z) := by
  unfold diff; fun_prop
@[fun_prop] lemma cpos {Y : Type u} [TopologicalSpace Y] {f g : Y → I}
    (a : Continuous f) (b : Continuous g) : Continuous fun z => pos (f z) (g z) :=
  continuous_projIcc.comp (cdiff a b)
@[fun_prop] lemma cneg {Y : Type u} [TopologicalSpace Y] {f g : Y → I}
    (a : Continuous f) (b : Continuous g) : Continuous fun z => neg (f z) (g z) :=
  continuous_projIcc.comp (cdiff a b).neg

def bend (r s : I) (z : part D B) :=
  if diff r s ≤ 0 then glob D h (neg r s) z.val else disk D h (pos r s) z

lemma bendL (r s : I) (z : part D B) (a : pos r s = 0) :
    bend D h r s z = glob D h (neg r s) z.val := by
  unfold bend
  split
  · rfl
  · rename_i e
    rw [a,d0,show neg r s = 0 from low _ (neg_nonpos.mpr (le_of_not_ge e))]
lemma bendR (r s : I) (z : part D B) (a : neg r s = 0) :
    bend D h r s z = disk D h (pos r s) z := by
  unfold bend
  split
  · rename_i e
    rw [a,show pos r s = 0 from low _ e,d0]
  · rfl


def slide : Fill D h (Cn D h) where
  G r t z := glob D h (max t r) z
  Bc := bend D h
  Q r t s z := sq D h (max t (neg r s)) (pos r s) z
  cg := by unfold glob; fun_prop
  cb := by
    unfold bend
    refine continuous_if_le (cdiff continuous_fst continuous_snd.fst) continuous_const
      (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) ?_
    · unfold glob; fun_prop
    · unfold disk; fun_prop
    · rintro ⟨r,s,z⟩ e
      change diff r s = 0 at e
      change glob D h (neg r s) z.val = disk D h (pos r s) z
      simp [neg,pos,e,c0,d0]
  cq := by unfold sq; fun_prop
  og _ _ _ := rfl
  ob r s z := by unfold bend; split <;> rfl
  oq _ _ _ _ := rfl
  gt _ z := by rw [xm1,g1]
  gx _ _ _ := ga _ _ _ _
  bb r z := by rw [bendL _ _ _ _ _ (pz r),nz,xm0]
  bt r z := by rw [bendR _ _ _ _ _ (no r),po,d1]
  bx r s x := by
    rcases pos_neg r s with e|e
    · rw [bendL _ _ _ _ _ e]; exact ga _ _ _ _
    · rw [bendR _ _ _ _ _ e,da]
  qb r t z := by rw [pz,nz,q0]
  qt r t z := by rw [po,q1]
  qx _ _ _ _ := qa _ _ _ _ _
  ql r s z := by
    rw [xm0]
    rcases pos_neg r s with e|e
    · rw [bendL _ _ _ _ _ e,e,q0]; rfl
    · rw [bendR _ _ _ _ _ e,e,s0]
  qr r _ _ := by rw [xm1,s1]

lemma slideStart : (slide D h).atTime 0 = ident _ := by
  apply maps_ext
  apply cn_ind
  · intro t z
    exact congrArg (fun r => glob D h r z) (mx0 t)
  · intro s z
    exact (bendR D h 0 s z (n0 s)).trans (congrArg (fun i => disk D h i z) (p0 s))
  · intro t s z
    change sq D h (max t (neg 0 s)) (pos 0 s) z = sq D h t s z
    rw [p0,n0,mx0]

lemma slideEnd (t : I) (z : D.total) : (slide D h).G 1 t z = (Cn D h).sec (D.proj z) := by
  change glob D h (max t 1) z = _
  rw [mx1,g1]


lemma onto : Function.Surjective (π D h).map := by
  apply lat_ind
  · exact fun x => ⟨_,(π D h).based x⟩
  intro s
  apply loc_ind
  · intro x
    exact ⟨_,((π D h).based x).trans (la s x).symm⟩
  · intro z
    exact ⟨disk D h (rev s) z,(πb _ _ _ _).trans
      (congrArg (fun t => lat _ t (piece D h z)) (unitInterval.symm_symm s))⟩
  · intro t z
    exact ⟨sq D h t (rev s) z,(πq _ _ _ _ _).trans
      (congrArg (fun u => lat _ u (edge D h (t,z))) (unitInterval.symm_symm s))⟩

def retime (F : Sectioned X) : C(I × F.suspend.total,F.suspend.total) :=
  let g : C(I × X,F.suspend.total) :=
    ⟨fun z => F.suspend.sec z.2,F.suspend.sec.continuous.comp continuous_snd⟩
  let f : C(I × I × F.total,F.suspend.total) :=
    ⟨fun z => lat F (rev (pos z.1 (rev z.2.1))) z.2.2, by unfold lat; fun_prop⟩
  descend (r := F.SuspRel) (sumMap g f) (by
    intro r _ _ e
    cases e with
    | left z =>
      change lat F (rev (pos r (rev 0))) z = F.suspend.sec (F.proj z)
      simp
    | right z =>
      change lat F (rev (pos r (rev 1))) z = F.suspend.sec (F.proj z)
      simp
    | axis s x => exact la _ _)

lemma rightTrack (b : Maps (Loc D h).suspend (Cn D h))
    (hb : comp b (π D h) = (slide D h).atTime 1) :
    Track (ident _) (comp (π D h) b) := by
  let F := Loc D h
  have e (s : I) (z : F.total) :
      retime F (1,lat F (rev s) z) = lat F (rev (pos 1 s)) z := by
    change lat F (rev (pos 1 (rev (rev s)))) z = _
    rw [unitInterval.symm_symm]
  refine ⟨retime F,lat_ind F (fun _ => rfl) ?_,?_,fun r =>
    lat_ind F (fun _ => rfl) (fun _ _ => rfl),fun _ _ => rfl,fun _ _ h => h.elim⟩
  · intro t z
    change lat F (rev (pos 0 (rev t))) z = lat F t z
    rw [p0,unitInterval.symm_symm]
  · intro z
    obtain ⟨w,rfl⟩ := onto D h z
    change retime F (1,(π D h).map w) = (π D h).map ((comp b (π D h)).map w)
    rw [hb]
    revert w
    apply cn_ind
    · intro t z
      exact ((π D h).based (D.proj z)).symm.trans (congrArg (π D h).map (slideEnd D h t z)).symm
    · intro s z
      refine (e s (piece D h z)).trans ?_
      change _ = (π D h).map (bend D h 1 s z)
      rcases pos_neg 1 s with k|k
      · rw [bendL _ _ _ _ _ k,πg,k,unitInterval.symm_zero,l1]; rfl
      · rw [bendR _ _ _ _ _ k,πb]
    · intro t s z
      refine (e s (edge D h (t,z))).trans ?_
      change _ = lat F (rev (pos 1 s)) (edge D h (max t (neg 1 s),z))
      rcases pos_neg 1 s with k|k
      · rw [k,unitInterval.symm_zero,l1,l1]; rfl
      · rw [k,mx0]


def turn (a b c : C(I,I)) (d : C(I × I,I))
    (left : ∀ r, d (r,0) = 1) (right : ∀ r, d (r,1) = 0)
    (floor : ∀ r s, d (r,s) = 0 ∨ min (pos 1 s) (c r) = 0)
    (ceiling : ∀ r, a r = 1 ∨ b r = 1) (far : ∀ r, a r = 0 ∨ c r = 1) :
    Fill D h (obj D A).suspend where
  G _ _ z := (obj D A).suspend.sec (D.proj z)
  Bc r s z := lat _ (d (r,s)) (ii D A z.val)
  Q r t s z := lat _ (max (min t (a r)) (d (r,s)))
    (cc D A (max (min t (b r)) (min (pos 1 s) (c r))) z)
  cg := by fun_prop
  cb := by unfold lat ii; fun_prop
  cq := by unfold lat cc; fun_prop
  og _ _ _ := rfl
  ob _ _ _ := rfl
  oq _ _ _ _ := rfl
  gt _ _ := rfl
  gx _ _ x := congrArg _ (D.law x)
  bb r z := by rw [left,l1]; rfl
  bt r z := by rw [right,l0]; rfl
  bx r s x := la _ _
  qb r t z := by rw [left,mx1,l1]; rfl
  qt r t z := by
    rw [right,mx0]
    rcases far r with e|e
    · rw [e,mn0,l0]; rfl
    · rw [e,po,mn1,mx1,cc1,la]
  qx r t s x := by rw [cca,la]
  ql r s z := by
    rw [nm0,nm0,xm0,xm0]
    rcases floor r s with e|e
    · rw [e,l0,l0]; rfl
    · rw [e,cc0]; rfl
  qr r s z := by
    rw [nm1,nm1]
    rcases ceiling r with e|e
    · rw [e,xm1,l1]; rfl
    · rw [e,xm1,cc1,la]

def firstD : C(I × I,I) := ⟨fun z => neg 1 z.2, by fun_prop⟩
def lastD : C(I × I,I) := ⟨fun z => clip (1 - (1 + (rev z.1 : ℝ)) * z.2), by
  apply Continuous.comp (continuous_projIcc (h := zero_le_one))
  fun_prop⟩
lemma last0 (s : I) : lastD (0,s) = neg 1 s := by
  change clip (1 - (1 + (rev 0 : ℝ)) * s) = clip (-diff 1 s)
  congr 1
  simp [diff]; ring
lemma last1 (s : I) : lastD (1,s) = rev s := by
  change clip (1 - (1 + (rev 1 : ℝ)) * s) = _
  rw [unitInterval.symm_one]
  simp only [show ((0 : I) : ℝ) = 0 from rfl,add_zero,one_mul]
  exact clip_val (rev s)

lemma triangle : Track (boundary (change D h)) (comp (up O (res D h)) (π D h)) := by
  let Z : C(I,I) := .const _ 0
  let U : C(I,I) := .const _ 1
  let R : C(I,I) := ⟨rev,unitInterval.continuous_symm⟩
  have l (r : I) : firstD (r,0) = 1 := nz 1
  have m (r : I) : firstD (r,1) = 0 := no 1
  have k (c : C(I,I)) (r s : I) : firstD (r,s) = 0 ∨ min (pos 1 s) (c r) = 0 := by
    rcases pos_neg 1 s with e|e
    · right; rw [e,nm0]
    · exact Or.inl e
  let f := turn D h U (.id _) U firstD l m (k _) (fun _ => .inl rfl) (fun _ => .inr rfl)
  let g := turn D h R U U firstD l m (k _) (fun _ => .inr rfl) (fun _ => .inr rfl)
  let j := turn D h Z U R firstD l m (k _) (fun _ => .inr rfl) (fun _ => .inl rfl)
  let i := turn D h Z U Z lastD
    (fun r => by change clip (1 - (1 + (rev r : ℝ)) * (0 : I)) = 1; simp [c1])
    (fun r => by
      change clip (1 - (1 + (rev r : ℝ)) * (1 : I)) = 0
      apply low
      simp [r.property.2])
    (fun r s => .inr (mn0 _)) (fun _ => .inr rfl) (fun _ => .inl rfl)
  have start := (slide D h).track
  rw [slideStart] at start
  have e := trComp start (boundary (change D h)) (ident _)
  have e₀ : comp (boundary (change D h)) ((slide D h).atTime 1) = f.atTime 0 := by
    apply maps_ext
    apply cn_ind
    · intro t z
      exact (congrArg (boundary (change D h)).map (slideEnd D h t z)).trans
        ((boundary (change D h)).based _)
    · intro s z
      change (boundary (change D h)).map (bend D h 1 s z) = lat _ (neg 1 s) (ii D A z.val)
      rcases pos_neg 1 s with a|a
      · rw [bendL _ _ _ _ _ a]; rfl
      · rw [bendR _ _ _ _ _ a,a,l0]; rfl
    · intro t s z
      change lat _ (max t (neg 1 s)) (cc D A (pos 1 s) z) =
        lat _ (max (min t 1) (neg 1 s)) (cc D A (max (min t 0) (min (pos 1 s) 1)) z)
      rw [mn1,mn1,mn0,xm0]

  have fg : f.atTime 1 = g.atTime 0 := by
    apply maps_ext
    apply cn_ind
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro t s z
      change lat _ (max (min t 1) (neg 1 s)) (cc D A (max (min t 1) (min (pos 1 s) 1)) z) =
        lat _ (max (min t (rev 0)) (neg 1 s)) (cc D A (max (min t 1) (min (pos 1 s) 1)) z)
      rw [unitInterval.symm_zero]
  have gj : g.atTime 1 = j.atTime 0 := by
    apply maps_ext
    apply cn_ind
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro t s z
      change lat _ (max (min t (rev 1)) (neg 1 s)) (cc D A (max (min t 1) (min (pos 1 s) 1)) z) =
        lat _ (max (min t 0) (neg 1 s)) (cc D A (max (min t 1) (min (pos 1 s) (rev 0))) z)
      rw [unitInterval.symm_one,unitInterval.symm_zero]
  have ji : j.atTime 1 = i.atTime 0 := by
    apply maps_ext
    apply cn_ind
    · exact fun _ _ => rfl
    · intro s z
      exact congrArg (fun t => lat _ t (ii D A z.val)) (last0 s).symm
    · intro t s z
      change lat _ (max (min t 0) (neg 1 s)) (cc D A (max (min t 1) (min (pos 1 s) (rev 1))) z) =
        lat _ (max (min t 0) (lastD (0,s))) (cc D A (max (min t 1) (min (pos 1 s) 0)) z)
      rw [unitInterval.symm_one,last0]
  have final : i.atTime 1 = comp (up O (res D h)) (π D h) := by
    apply maps_ext
    apply cn_ind
    · intro t z
      exact ((up O (res D h)).based (D.proj z)).symm
    · intro s z
      exact (congrArg (fun a => lat _ a (ii D A z.val)) (last1 s)).trans
        (upLat O (res D h) (rev s) (piece D h z)).symm
    · intro t s z
      change lat _ (max (min t 0) (lastD (1,s))) (cc D A (max (min t 1) (min (pos 1 s) 0)) z) = _
      rw [last1,mn0,mn0,mn1,mx0,xm0]
      exact (upLat O (res D h) (rev s) (edge D h (t,z))).symm
  change Track (boundary (change D h)) (comp (boundary (change D h)) ((slide D h).atTime 1)) at e
  rw [e₀] at e
  have a := f.track
  have b := g.track
  have c := j.track
  have d := i.track
  rw [fg] at a
  rw [gj] at b
  rw [ji] at c
  rw [final] at d
  exact trJoin e (trJoin a (trJoin b (trJoin c d)))

end Layer

open Layer in
theorem layers : SectionModel.layers.{u} := by
  intro O P L X D E A B h n
  obtain ⟨b,hb⟩ := factor D h (slide D h) (slideEnd D h)
  have left := (slide D h).track
  rw [slideStart,← hb] at left
  let M : Model O (change D h) (res D h) :=
    ⟨π D h,b,left,rightTrack D h b hb,triangle O D h⟩
  refine finish O P L D h M ?_ (fun t z => πb D h t z) E n
  intro z
  exact (congrArg (π D h).map (cBot (change D h) (ii D A z)).symm).trans (πg D h 0 z)

end IndexGeometry.TOP08.FibreSectionModel


namespace IndexGeometry.TOP08.FibreSectionModel
open FibreEvaluationSpec ThomFamily SectionModel Relative SectionDegree
universe u
variable {X : TopCat.{u}} (D E : Sectioned X) {A B : Set X} (h : A ⊆ B)

/-- A map on B and its specified nullhomotopy on A. Neither datum requires
a choice of extension beyond B. -/
structure OnPair where
  f : C(part D B,E.total)
  fibreMap : ∀ z, E.proj (f z) = D.proj z.val
  based : ∀ x, f (axisPoint D B x) = E.sec x.val
  H : C(I × part D A,E.total)
  start : ∀ z, H (0,z) = f (Layer.emb D h z)
  stop : ∀ z, H (1,z) = E.sec (D.proj z.val)
  fibre : ∀ t z, E.proj (H (t,z)) = D.proj z.val
  axis : ∀ t x, H (t,axisPoint D A x) = E.sec x.val

open Layer in
def pairEquiv : Maps (localObj D h) E ≃ OnPair D E h where
  toFun g :=
    ⟨g.map.comp (piece D h),fun z => g.over (piece D h z),
      fun x => (congrArg g.map (piece_axis D h x)).trans (g.based _),
      g.map.comp (edge D h),fun z => congrArg g.map (edge0 D h z),
      fun z => (congrArg g.map (edge1 D h z)).trans (g.based _),
      fun t z => g.over (edge D h (t,z)),
      fun t x => (congrArg g.map (edge_axis D h t x)).trans (g.based _)⟩
  invFun a := by
    refine ⟨⟨Quot.lift (Sum.elim (Sum.elim E.sec a.f) a.H) ?_,
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨continuous_sumElim.mpr ⟨E.sec.continuous,a.f.continuous⟩,a.H.continuous⟩)⟩,
        ?_,fun _ => rfl,fun _ e => e.elim⟩
    · intro _ _ e
      cases e with
      | based x => exact a.based x
      | bottom z => exact a.start z
      | top z => exact a.stop z
      | axis t x => exact a.axis t x
    · exact loc_ind D h E.law a.fibreMap a.fibre
  left_inv g := maps_ext (loc_ind D h (fun x => (g.based x).symm)
    (fun _ => rfl) (fun _ _ => rfl))
  right_inv _ := rfl

/-- At every finite representative stage of the stable layer. -/
def pairStage {O : Operations.{u}} (J : Adjunction O) (n : ℤ) (m : ℕ) :=
  (coords J (localObj D h) E n m).trans
    (pairEquiv D (iter (iter (stage (stage E n.toNat) m) m) (-n).toNat) h)

end IndexGeometry.TOP08.FibreSectionModel

