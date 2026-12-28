import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualWallExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim

noncomputable section
namespace JointTopology.RelativeTrace
open HandleData SurgeryData Surgery Topology Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C : Cobordism L M}

private theorem quotientComparison {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {q : X → Z} (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (fib : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (p x) = q x := by
  choose i hi using hp.surjective
  choose j hj using hq.surjective
  have l (x) : q (i (p x)) = q x := (fib _ _).mp (hi _)
  have r (x) : p (j (q x)) = p x := (fib _ _).mpr (hj _)
  exact ⟨{ toFun := q ∘ i
           invFun := p ∘ j
           left_inv := fun y => (r (i y)).trans (hi y)
           right_inv := fun z => (l (j z)).trans (hj z)
           continuous_toFun := hp.continuous_iff.mpr
             ((show (q ∘ i) ∘ p = q from funext l).symm ▸ hq.continuous)
           continuous_invFun := hq.continuous_iff.mpr
             ((show (p ∘ j) ∘ q = p from funext r).symm ▸ hp.continuous) },l⟩

private def markBody (T : Trace a C) : (L.X × unitInterval) ⊕ Handle k q → C.W.X :=
  Sum.elim (T.step.glue.old ∘ T.parametrization) T.step.glue.block

private theorem markQuotient (T : Trace a C) : IsQuotientMap (markBody T) := by
  let e := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective T.parametrization
    ⟨T.product.1.1.injective,T.product.2⟩) T.product.1.1.continuous T.product.1.1.isOpenMap
  rw [show markBody T = Sum.elim T.step.glue.old T.step.glue.block ∘
      e.sumCongr (Homeomorph.refl (Handle k q)) by funext x; cases x <;> rfl]
  exact T.step.glue.quotientMap.comp (Homeomorph.isQuotientMap _)

private theorem markMeet (T : Trace a C) (p : L.X × unitInterval) (z : Handle k q) :
    markBody T (.inl p) = markBody T (.inr z) ↔
      ∃ w, (a.a w,(1 : unitInterval)) = p ∧ wall w = z := by
  refine (T.step.glue.meet _ _).trans ?_
  simp only [Function.comp_apply,T.level,T.product.1.1.injective.eq_iff]

variable {D : Cobordism L M}

theorem markedHomeomorph (T : Trace a C) (U : Trace a D)
    (hk : T.step.endMap.keep = U.step.endMap.keep)
    (hi : T.step.endMap.insert = U.step.endMap.insert) :
    ∃ e : C.W.X ≃ₜ D.W.X,
      (∀ x, e (C.incoming.map x) = D.incoming.map x) ∧
      (∀ y, e (C.outgoing.map y) = D.outgoing.map y) ∧
      (∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p)) ∧
      (∀ z, e (T.step.glue.block z) = U.step.glue.block z) := by
  obtain ⟨e,he⟩ := quotientComparison (markQuotient T) (markQuotient U) (by
    rintro (x|x) (y|y)
    · exact (T.step.glue.oldEmb.injective.comp T.product.1.1.injective).eq_iff.trans
        (U.step.glue.oldEmb.injective.comp U.product.1.1.injective).eq_iff.symm
    · exact (markMeet T x y).trans (markMeet U x y).symm
    · exact eq_comm.trans (((markMeet T y x).trans (markMeet U y x).symm).trans eq_comm)
    · exact T.step.glue.blockEmb.injective.eq_iff.trans U.step.glue.blockEmb.injective.eq_iff.symm)
  refine ⟨e,?_,?_,fun p => he (.inl p),fun p => he (.inr p)⟩
  · intro x
    rw [← T.bottom,← U.bottom]
    exact he (.inl (x,0))
  · intro y
    obtain ⟨x,rfl⟩ := T.step.endMap.quotientMap.surjective y
    cases x with
    | inl x =>
      rw [Sum.elim_inl,T.step.oldEnd,hk,U.step.oldEnd,T.level,U.level]
      exact he (.inl (x.val,1))
    | inr x =>
      rw [Sum.elim_inr,T.step.newEnd,hi,U.step.newEnd]
      exact he (.inr _)

open Filter
/-- Smooth comparison tested on continuous germs, for maps that are only
defined geometrically on an open neighborhood. -/
def localMatch (C D : Cobordism L M) (g : C.W.X → D.W.X) (z : C.W.X) : Prop :=
  ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (f : s → C.W.X) (x : s),
    f x = z → ContinuousAt f x →
    (charts C.W.smooth s f x ↔ charts D.W.smooth s (g ∘ f) x)

private theorem localComparisonAt {X : Type*} {P : Plots X} {i : X → C.W.X} {j : X → D.W.X}
    (e : C.W.X → D.W.X) (he : ∀ x, e (i x) = j x) (p : X)
    (hi : matchesAt P (charts C.W.smooth) i p)
    (hj : matchesAt P (charts D.W.smooth) j p)
    (hr : range i ∈ 𝓝 (i p)) (inj : Function.Injective i) :
    localMatch C D e (i p) := by
  intro n s f x hx hc
  · classical
    let : Nonempty X := ⟨p⟩
    let l := Function.invFun i ∘ f
    have hl : l x = p := by simp [l,hx,Function.leftInverse_invFun inj _]
    have eq : i ∘ l =ᶠ[𝓝 x] f := by
      rw [← hx] at hr
      filter_upwards [hc.eventually hr] with y hy
      exact Function.invFun_eq hy
    have eq' : j ∘ l =ᶠ[𝓝 x] e ∘ f := by
      rw [← show e ∘ i = j from funext he]
      exact eq.fun_comp e
    exact (DGlue.chartsCongr _ eq).symm.trans (((hi n s l x hl).symm.trans
      (hj n s l x hl)).trans (DGlue.chartsCongr _ eq'))

private theorem comparisonAt {X : Type*} {P : Plots X} {i : X → C.W.X} {j : X → D.W.X}
    (e : C.W.X ≃ₜ D.W.X) (he : ∀ x, e (i x) = j x) (p : X)
    (hi : matchesAt P (charts C.W.smooth) i p)
    (hj : matchesAt P (charts D.W.smooth) j p)
    (hr : range i ∈ 𝓝 (i p)) (inj : Function.Injective i) :
    matchesAt (charts C.W.smooth) (charts D.W.smooth) e (i p) := by
  intro n s f x hx
  by_cases hc : ContinuousAt f x
  · exact localComparisonAt (C := C) (D := D) e he p hi hj hr inj n s f x hx hc
  · exact iff_of_false (fun h => hc h.1) (fun h =>
      hc (e.isEmbedding.continuousAt_iff.mpr h.1))

private theorem summandOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (i : X → Z) (j : Y → Z) (hj : Continuous j)
    (cover : ∀ z, z ∈ range i ∨ z ∈ range j)
    {x : X} (hx : ∀ y, i x ≠ j y) : range i ∈ 𝓝 (i x) := by
  have h : i x ∉ range j := by rintro ⟨y,hy⟩; exact hx y hy.symm
  exact mem_of_superset ((isCompact_range hj).isClosed.isOpen_compl.mem_nhds h)
    (fun z hz => (cover z).resolve_right hz)

private theorem traceCover (T : Trace a C) (x : C.W.X) :
    x ∈ range (T.step.glue.old ∘ T.parametrization) ∨ x ∈ range T.step.glue.block := by
  obtain ⟨p,rfl⟩ := (markQuotient T).surjective x
  cases p
  · exact Or.inl (mem_range_self _)
  · exact Or.inr (mem_range_self _)

attribute [local instance] Radial.ballCompact

theorem comparisonOnBlock (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (he : ∀ p, e (T.step.glue.block p) = U.step.glue.block p)
    (p : Handle k q) (hp : p ∉ range wall)
    (ht : T.step.glue.block p ∉ T.step.glue.rounding.zone)
    (hu : U.step.glue.block p ∉ U.step.glue.rounding.zone) :
    matchesAt (charts C.W.smooth) (charts D.W.smooth) e (T.step.glue.block p) := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace L.X := L.closed.1
  apply comparisonAt (C := C) (D := D) e he p (T.step.glue.added p ht hp)
    (U.step.glue.added p hu hp) _ T.step.glue.blockEmb.injective
  apply summandOpen _ _ (T.step.glue.oldEmb.continuous.comp T.product.1.1.continuous)
    (fun z => (traceCover T z).symm)
  intro x h
  obtain ⟨w,_,hw⟩ := (T.step.glue.meet _ _).mp h.symm
  exact hp ⟨w,hw⟩

private theorem oldMatches (T : Trace a C) (p : L.X × unitInterval)
    (hp : ∀ w, (a.a w,(1:unitInterval)) ≠ p)
    (ht : T.step.glue.old (T.parametrization p) ∉ T.step.glue.rounding.zone) :
    matchesAt (pair (charts L.smooth) (ambient Subtype.val)) (charts C.W.smooth)
      (T.step.glue.old ∘ T.parametrization) p := by
  have hn : T.parametrization p ∉ range (T.top.map ∘ a.a) := by
    rintro ⟨w,hw⟩
    rw [Function.comp_apply,T.level] at hw
    exact hp w (T.product.1.1.injective hw)
  intro n s f x hx
  exact (T.product.1.2 p n s f x hx).trans
    (T.step.glue.original _ ht hn n s _ x (congrArg T.parametrization hx))

theorem comparisonOnCylinder (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (he : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (p : L.X × unitInterval) (hp : ∀ w, (a.a w,(1:unitInterval)) ≠ p)
    (ht : T.step.glue.old (T.parametrization p) ∉ T.step.glue.rounding.zone)
    (hu : U.step.glue.old (U.parametrization p) ∉ U.step.glue.rounding.zone) :
    matchesAt (charts C.W.smooth) (charts D.W.smooth) e (T.step.glue.old (T.parametrization p)) := by
  have := C.W.smooth.topologicalManifold.hausdorff
  apply comparisonAt (C := C) (D := D) (i := T.step.glue.old ∘ T.parametrization)
    (j := U.step.glue.old ∘ U.parametrization) e he p (oldMatches T p hp ht)
    (oldMatches U p hp hu) _ (T.step.glue.oldEmb.injective.comp T.product.1.1.injective)
  apply summandOpen _ _ T.step.glue.blockEmb.continuous (traceCover T)
  intro z h
  obtain ⟨w,hw,_⟩ := (markMeet T p z).mp h
  exact hp w hw

private theorem noSphere (x : Sphere 0) : False := by
  have h := x.property
  rw [Subsingleton.elim x.val 0, norm_zero] at h
  exact zero_ne_one h

theorem outsideZone (T : Trace a C) (h : k = 0 ∨ q = 0) (x : C.W.X) :
    x ∉ T.step.glue.rounding.zone := by
  rintro ⟨⟨⟨u,v⟩,p⟩,_,_⟩
  rcases h with rfl|rfl
  · exact noSphere u
  · exact noSphere v

theorem birth {b : Framing L 0 q} (T : Trace b C) (U : Trace b D)
    (hk : T.step.endMap.keep = U.step.endMap.keep)
    (hi : T.step.endMap.insert = U.step.endMap.insert) :
    ∃ e : C.W.X ≃ₜ D.W.X,
      (∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) ∧
      (∀ x, e (C.incoming.map x) = D.incoming.map x) ∧
      (∀ y, e (C.outgoing.map y) = D.outgoing.map y) := by
  obtain ⟨e,l,r,c,h⟩ := markedHomeomorph T U hk hi
  refine ⟨e,?_,l,r⟩
  intro x
  rcases traceCover T x with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact comparisonOnCylinder T U e c p (fun w => (noSphere w.1).elim)
      (outsideZone T (.inl rfl) _) (outsideZone U (.inl rfl) _)
  · exact comparisonOnBlock T U e h p (by rintro ⟨w,_⟩; exact noSphere w.1)
      (outsideZone T (.inl rfl) _) (outsideZone U (.inl rfl) _)

private theorem throughOpen {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {P : Plots A} {Q : Plots X} {j : A → X} {i : X → C.W.X}
    (hj : openProduct P Q j) (hi : IsEmbedding i)
    (loc : ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (f g : s → X) (x : s), f =ᶠ[𝓝 x] g → (@Q n s f x ↔ Q s g x))
    (cont : ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (f : s → X) (x : s), @Q n s f x → ContinuousAt f x)
    (a : A) (h : matchesAt P (charts C.W.smooth) (i ∘ j) a) :
    matchesAt Q (charts C.W.smooth) i (j a) := by
  intro n s f x hx
  by_cases hc : ContinuousAt f x
  · classical
    let : Nonempty A := ⟨a⟩
    let l := Function.invFun j ∘ f
    have hl : l x = a := by simp [l,hx,Function.leftInverse_invFun hj.1.injective _]
    have eq : j ∘ l =ᶠ[𝓝 x] f := by
      filter_upwards [hc.eventually (hj.1.isOpen_range.mem_nhds
        (show f x ∈ range j from ⟨a,hx.symm⟩))] with y hy
      exact Function.invFun_eq hy
    exact (loc n s _ _ x eq).symm.trans (((hj.2 a n s l x hl).symm.trans
      (h n s l x hl)).trans (DGlue.chartsCongr _ (eq.fun_comp i)))
  · exact iff_of_false (fun h => hc (cont n s f x h)) (fun h =>
      hc (hi.continuousAt_iff.mpr h.1))

private theorem handleCont (n : ℕ) (s : Set (SmoothManifolds.ModelData.Euclidean n))
    (f : s → Handle k q) (x : s) (h : handlePlots k q s f x) : ContinuousAt f x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h
  have hc := (hg.continuousOn.continuousAt (ho.mem_nhds hx)).comp
    (continuous_subtype_val.continuousAt (x := x))
  have H : ContinuousAt (fun y => ((f y).1.val,(f y).2.val)) x := hc.congr he
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).continuousAt_iff.mpr H

private theorem handleLocal (n : ℕ) (s : Set (SmoothManifolds.ModelData.Euclidean n))
    (f g : s → Handle k q) (x : s) (he : f =ᶠ[𝓝 x] g) :
    handlePlots k q s f x ↔ handlePlots k q s g x := by
  unfold handlePlots ambient
  exact ⟨fun ⟨U,o,m,F,h,e⟩ => ⟨U,o,m,F,h,e.trans (he.fun_comp _)⟩,
    fun ⟨U,o,m,F,h,e⟩ => ⟨U,o,m,F,h,e.trans (he.symm.fun_comp _)⟩⟩

private abbrev Half (U : Set (Wall k q)) (r : ℝ) := U × Ico (0:ℝ) r
private def halfPlots (U : Set (Wall k q)) (r : ℝ) : Plots (Half U r) :=
  ambient (fun p => (p.1.val.1.val,p.1.val.2.val,p.2.val))

private def positive {U : Set (Wall k q)} {r : ℝ} (p : Half U r) : Band U r :=
  (p.1,⟨p.2.val,by linarith [p.2.property.1,p.2.property.2],p.2.property.2⟩)

private def negative {U : Set (Wall k q)} {r : ℝ} (p : Half U r) : Band U r :=
  (p.1,⟨-p.2.val,neg_lt_neg p.2.property.2,by linarith [p.2.property.1,p.2.property.2]⟩)

private theorem negativePlot {U : Set (Wall k q)} {r : ℝ} (p : Half U r) :
    matchesAt (halfPlots U r) (bandPlots U r) negative p := by
  intro n s f x _
  constructor
  · rintro ⟨A,o,m,g,h,e⟩
    refine ⟨A,o,m,fun y => ((g y).1,(g y).2.1,-(g y).2.2),
      h.fst.prodMk (h.snd.fst.prodMk h.snd.snd.neg),?_⟩
    filter_upwards [e] with y hy
    change g y.val = _ at hy
    rw [hy]
    rfl
  · rintro ⟨A,o,m,g,h,e⟩
    refine ⟨A,o,m,fun y => ((g y).1,(g y).2.1,-(g y).2.2),
      h.fst.prodMk (h.snd.fst.prodMk h.snd.snd.neg),?_⟩
    filter_upwards [e] with y hy
    change g y.val = _ at hy
    rw [hy]
    simp [Function.comp_def,negative]

theorem wallRestrictions (T : Trace a C) (z : Wall k q)
    (hz : T.step.glue.old (T.top.map (a.a z)) ∉ T.step.glue.rounding.zone) :
    matchesAt (charts T.cylinder.smooth) (charts C.W.smooth) T.step.glue.old (T.top.map (a.a z)) ∧
    matchesAt (handlePlots k q) (charts C.W.smooth) T.step.glue.block (wall z) := by
  obtain ⟨U,r,_,hu,hr,_,j,l,h,hj,hl,hh,h0,hj'⟩ := T.step.glue.glue z hz
  let p : Half U r := (⟨z,hu⟩,⟨0,le_rfl,hr⟩)
  have el : T.step.glue.old ∘ l = j ∘ positive := funext fun w =>
    (hj' w (positive w).2 rfl).1.symm
  have eh : T.step.glue.block ∘ h = j ∘ negative := funext fun w =>
    ((hj' w (positive w).2 rfl).2 (negative w).2 rfl).symm
  constructor
  · change matchesAt _ _ _ ((T.top.map ∘ a.a) p.1.val)
    rw [← (h0 p rfl).1]
    apply throughOpen (C := C) hl T.step.glue.oldEmb
      (fun _ _ _ _ _ he => DGlue.chartsCongr _ he) (fun _ _ _ _ h => h.1) p
    rw [el]
    intro n s f x hx
    exact hj.2 _ n s (positive ∘ f) x (congrArg positive hx)
  · change matchesAt _ _ _ (wall p.1.val)
    rw [← (h0 p rfl).2]
    apply throughOpen (C := C) hh T.step.glue.blockEmb handleLocal handleCont p
    rw [eh]
    intro n s f x hx
    exact (negativePlot p n s f x hx).trans
      (hj.2 _ n s (negative ∘ f) x (congrArg negative hx))

theorem blockOutside (T : Trace a C) (p : Handle k q)
    (hp : T.step.glue.block p ∉ T.step.glue.rounding.zone) :
    matchesAt (handlePlots k q) (charts C.W.smooth) T.step.glue.block p := by
  by_cases h : p ∈ range wall
  · obtain ⟨z,rfl⟩ := h
    rw [← (T.step.glue.meet _ _).mpr ⟨z,rfl,rfl⟩] at hp
    exact (wallRestrictions T z hp).2
  exact T.step.glue.added p hp h

theorem cylinderOutside (T : Trace a C) (x : T.cylinder.X)
    (hx : T.step.glue.old x ∉ T.step.glue.rounding.zone) :
    matchesAt (charts T.cylinder.smooth) (charts C.W.smooth) T.step.glue.old x := by
  by_cases h : x ∈ range (T.top.map ∘ a.a)
  · obtain ⟨z,rfl⟩ := h
    exact (wallRestrictions T z hx).1
  exact T.step.glue.original x hx h

open SmoothManifolds

/-- Change the cylinder coordinates by a diffeomorphism relative to both ends. -/
private def reparam (T : Trace a C) (F : T.cylinder.X ≃ₜ T.cylinder.X)
    (hf : IsDiffeomorphism T.cylinder.smooth T.cylinder.smooth F)
    (ht : ∀ y, F (T.top.map y) = T.top.map y)
    (hb : ∀ y, F (T.parametrization (y,0)) = T.parametrization (y,0)) : Trace a C where
  collars := T.collars
  cylinder := T.cylinder
  parametrization := F ∘ T.parametrization
  product := by
    refine ⟨⟨F.isOpenEmbedding.comp T.product.1.1,?_⟩,F.surjective.comp T.product.2⟩
    intro z n s f x h
    exact (T.product.1.2 z n s f x h).trans (DGlue.diffeoPlots hf _ _)
  top := T.top
  level := fun y => by simp only [Function.comp_apply,← T.level,ht]
  step := T.step
  bottom := fun y => by simp only [Function.comp_apply,hb,T.bottom]

private theorem capAway {b : Framing L k 0} (T : Trace b C) (U : Trace b D)
    (e : C.W.X ≃ₜ D.W.X)
    (hc : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (hh : ∀ p, e (T.step.glue.block p) = U.step.glue.block p)
    (hw : ∀ w, matchesAt (charts C.W.smooth) (charts D.W.smooth) e
      (T.step.glue.old (T.top.map (b.a w)))) :
    ∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x := by
  intro x
  rcases traceCover T x with ⟨p,rfl⟩|⟨p,rfl⟩
  · by_cases h : ∃ w, (b.a w,(1:unitInterval)) = p
    · obtain ⟨w,rfl⟩ := h
      simpa only [Function.comp_apply,T.level] using hw w
    exact comparisonOnCylinder T U e hc p (not_exists.mp h)
      (outsideZone T (.inr rfl) _) (outsideZone U (.inr rfl) _)
  · by_cases h : p ∈ range wall
    · obtain ⟨w,rfl⟩ := h
      rw [← (T.step.glue.meet _ _).mpr ⟨w,rfl,rfl⟩]
      exact hw w
    exact comparisonOnBlock T U e hh p h
      (outsideZone T (.inr rfl) _) (outsideZone U (.inr rfl) _)

private theorem agreeAtWall (T : Trace a C)
    (c : Collar L.smooth T.cylinder T.top.map)
    {F G : C.W.X → D.W.X} (r : ℝ) (hr : 0 < r)
    (hc : ∀ p : L.X × Ico (0:ℝ) c.width, p.2.val < r → F (T.step.glue.old (c.j p)) = G (T.step.glue.old (c.j p)))
    (hb : ∀ p, F (T.step.glue.block p) = G (T.step.glue.block p)) (w : Wall k q) :
    F =ᶠ[𝓝 (T.step.glue.old (T.top.map (a.a w)))] G := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace L.X := L.closed.1
  have : CompactSpace T.cylinder.X := by
    rw [← isCompact_univ_iff,← Set.range_eq_univ.mpr T.product.2]
    exact isCompact_range T.product.1.1.continuous
  let S := c.j '' {p | p.2.val < r}
  have ho : IsOpen S := c.product.1.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hn : T.step.glue.old (T.top.map (a.a w)) ∉ T.step.glue.old '' Sᶜ := by
    rintro ⟨x,hx,e⟩
    rw [T.step.glue.oldEmb.injective e] at hx
    exact hx ⟨_,hr,c.base _⟩
  filter_upwards [((ho.isClosed_compl.isCompact.image
    T.step.glue.oldEmb.continuous).isClosed.isOpen_compl.mem_nhds hn)] with y hy
  obtain ⟨p,rfl⟩ := T.step.glue.quotientMap.surjective y
  cases p with
  | inr p => exact hb p
  | inl x =>
    have hx : x ∈ S := by
      by_contra h
      exact hy ⟨x,h,rfl⟩
    obtain ⟨p,hp,rfl⟩ := hx
    exact hc p hp

private theorem sameGerm (e : C.W.X ≃ₜ D.W.X) {g : C.W.X → D.W.X} {z : C.W.X}
    (h : e =ᶠ[𝓝 z] g) (hg : localMatch C D g z) :
    matchesAt (charts C.W.smooth) (charts D.W.smooth) e z := by
  intro n s f x hx
  by_cases hc : ContinuousAt f x
  · rw [← hx] at h
    exact (hg n s f x hx hc).trans (DGlue.chartsCongr _ (h.comp_tendsto hc)).symm
  exact iff_of_false (fun a => hc a.1) (fun a => hc (e.isEmbedding.continuousAt_iff.mpr a.1))

/-- A local comparison across a cap wall suffices. Only the germs of G at
the wall must be smooth. On the cylinder side use the two indicated collars
over the top. On the disk side the comparison is the identity in disk coordinates. -/
theorem capFromCollars {b : Framing L k 0} (T : Trace b C) (U : Trace b D)
    (hk : T.step.endMap.keep = U.step.endMap.keep)
    (hi : T.step.endMap.insert = U.step.endMap.insert)
    (c j : Collar L.smooth T.cylinder T.top.map)
    (G : C.W.X → D.W.X)
    (hw : ∀ w, localMatch C D G
      (T.step.glue.old (T.top.map (b.a w))))
    (hg : ∀ p, G (T.step.glue.block p) = U.step.glue.block p)
    (hj : ∀ x (s : Ico (0:ℝ) j.width) (t : Ico (0:ℝ) c.width),
      s.val = t.val → ∀ p, T.parametrization p = j.j (x,s) →
      G (T.step.glue.old (c.j (x,t))) = U.step.glue.old (U.parametrization p)) :
    ∃ e : C.W.X ≃ₜ D.W.X,
      (∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) ∧
      (∀ x, e (C.incoming.map x) = D.incoming.map x) ∧
      (∀ y, e (C.outgoing.map y) = D.outgoing.map y) := by
  have : CompactSpace L.X := L.closed.1
  have := T.cylinder.smooth.topologicalManifold.hausdorff
  let bot := fun x => T.parametrization (x,0)
  have ho : IsOpen (range bot)ᶜ :=
    (isCompact_range (T.product.1.1.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hsub : T.top.map '' univ ⊆ (range bot)ᶜ := by
    rintro _ ⟨x,_,rfl⟩ ⟨y,h⟩
    rw [T.level] at h
    exact zero_ne_one (congrArg Prod.snd (T.product.1.1.injective h))
  obtain ⟨f,r,hf,hs,ht,hr,hrj,_,hfc⟩ :=
    CollarComparison.compareCollars j c univ isCompact_univ _ ho hsub
  obtain ⟨g,hg',hl,hr'⟩ := hf.2
  let F : T.cylinder.X ≃ₜ T.cylinder.X :=
    { toFun := f
      invFun := g
      left_inv := hl
      right_inv := hr'
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (hg' x).1 }
  have top (y) : F (T.top.map y) = T.top.map y := ht ⟨y,mem_univ _,rfl⟩
  have bottom (y) : F (bot y) = bot y := by
    by_contra h
    exact hs (subset_closure (show bot y ∈ {x | f x ≠ x} from h)) (mem_range_self y)
  let V := reparam T F hf top bottom
  obtain ⟨e,l,o,ec,eb⟩ := markedHomeomorph V U hk hi
  refine ⟨e,capAway V U e ec eb ?_,l,o⟩
  intro w
  apply sameGerm (C := C) (D := D) e _ (hw w)
  refine agreeAtWall (D := D) T c r hr ?_ (fun p => (eb p).trans (hg p).symm) w
  rintro ⟨x,t⟩ h
  let s : Ico (0:ℝ) j.width := ⟨t.val,t.property.1,lt_of_lt_of_le h hrj⟩
  obtain ⟨p,hp⟩ := T.product.2 (j.j (x,s))
  have he : F (T.parametrization p) = c.j (x,t) := by
    rw [hp]
    exact hfc x (mem_univ x) s t rfl h
  exact (congrArg (e ∘ T.step.glue.old) he.symm).trans
    ((ec p).trans (hj x s t rfl p hp).symm)


open scoped ContDiff

/-- A Whitney embedding detects smooth germs even for plots with arbitrary subset domain. -/
theorem whitneyPlots (W : Body.{u} d) :
    ∃ j : W.X → Euclidean (2*d+1), IsEmbedding j ∧
    ∀ z, matchesAt (charts W.smooth) (ambient j) id z := by
  obtain ⟨j,hj,_,_,e,he⟩ := ProperWhitney.exists_proper_embedding W.smooth
  have emb : IsEmbedding j := by
    rw [show j = Subtype.val ∘ e from funext fun x => (he x).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  refine ⟨j,emb,?_⟩
  rintro _ n s f x rfl
  constructor
  · intro h
    obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 (f x)
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp ((hj.1 _).2 c hc hx) h.1 rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (c (f y)).val) x from
        h.2 c hc hx)
  · intro h
    change ambient j s f x at h
    have hf : ContinuousAt f x := by
      obtain ⟨U,o,hx,g,hg,eq⟩ := h
      exact emb.continuousAt_iff.mpr (((hg.continuousOn.continuousAt
        (o.mem_nhds hx)).comp continuous_subtype_val.continuousAt).congr eq)
    refine ⟨hf,?_⟩
    intro c hc hx
    obtain ⟨U,o,m,F,hs,hF⟩ := (hj.1 _).2 c hc hx
    have hd := (hs.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)
    have hi : Function.Injective (fderiv ℝ F (c (f x)).val) := by
      rw [← FiniteRegularity.coordinateDerivative_eq c j (f x) hx _ ⟨F,hd.hasFDerivAt,hF⟩]
      exact hj.2 c hc _ hx
    obtain ⟨_,H,hH,_,A,ha,ma,inv⟩ := BoundaryImmersion.euclidean_immersion
      ⊤ (by simp) F U o hs _ m _ hd.hasFDerivAt hi
    have mem : j (f x) ∈ H.source := hF.eq_of_nhds ▸ (inv _ ma).1
    obtain ⟨V,hv,mv,g,hg,eg⟩ := Radial.ambient_comp h H.open_source mem hH.fst
    refine ⟨V,hv,mv,g,hg,?_⟩
    have cf : ContinuousAt (fun y => (c (f y)).val) x :=
      continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp hf)
    filter_upwards [eg, hf.eventually hF, cf.eventually (ha.mem_nhds ma)] with y hy ey my
    change g y.val = (H (j (f y))).1 at hy
    rw [hy,← ey,(inv _ my).2]
    rfl


section Coordinates
variable {n : ℕ} {K : Set (Euclidean n)} {W : Body.{u} n}

/-- Recover subset coordinates smoothly on the ambient body. -/
theorem inverseCoordinates (hK : IsCompact K) (i : K → W.X)
    (hi : IsEmbedding i)
    (hp : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z) :
    ∃ g : W.X → Euclidean n, (∀ x, g (i x) = x.val) ∧
      ∀ y, MapData.ManifoldContDiffToEuclideanAt ⊤ W.smooth.smoothStructure.val g y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,hpj⟩ := whitneyPlots W
  obtain ⟨F,hF,he⟩ := Radial.extendPlot (j ∘ i) (hj.continuous.comp hi.continuous)
    (hj.injective.comp hi.injective) Subtype.val (fun m s f x h =>
      (hp _ m s f x rfl).mpr ((hpj _ m s (i ∘ f) x rfl).mpr h))
  refine ⟨F ∘ j,he,?_⟩
  intro y
  obtain ⟨c,hc,hy⟩ := W.smooth.smoothStructure.property.1.1 y
  let e := c.symm
  let S := ModelData.modelSet n W.kind
  let p : S := c y
  have hs : charts W.smooth S e p := by
    have he : e p ∈ c.source := c.map_target (c.map_source hy)
    refine (DGlue.testChart W.smooth hc S e p he).mpr
      ⟨c.continuousAt_symm (c.map_source hy),univ,isOpen_univ,mem_univ _,id,
        contDiffOn_id,?_⟩
    filter_upwards [c.open_target.mem_nhds (c.map_source hy)] with z hz
    exact (congrArg Subtype.val (c.right_inv hz)).symm
  obtain ⟨U,ho,hm,H,hH,eq⟩ := Radial.ambient_comp
    ((hpj _ n S e p rfl).mp hs) isOpen_univ (mem_univ _) hF.contDiffOn
  refine SubmanifoldExtension.euclidean_smooth_of_chart W.smooth.smoothStructure.property.1
    hc hy ⟨U,ho,hm,H,hH,?_⟩
  filter_upwards [(c.continuousAt hy).eventually eq,c.open_source.mem_nhds hy] with z h hz
  exact h.trans (congrArg (F ∘ j) (c.left_inv hz))

private theorem derivativeOnto (hK : UniqueDiffOn ℝ K) (x : K)
    {F H : Euclidean n → Euclidean n}
    (hF : DifferentiableAt ℝ F x.val) (hH : DifferentiableAt ℝ H (F x.val))
    (he : ∀ᶠ z : K in 𝓝 x, H (F z.val) = z.val) :
    Function.Injective (fderiv ℝ H (F x.val)) := by
  have eq : H ∘ F =ᶠ[𝓝[K] x.val] id := by
    rw [← map_nhds_subtype_val x]
    exact eventually_map.mpr he
  have ed := (hK _ x.property).eq
    ((hH.hasFDerivAt.comp _ hF.hasFDerivAt).hasFDerivWithinAt)
    ((hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq eq he.self_of_nhds)
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ H (F x.val)).toLinearMap)).mpr
  exact fun y => ⟨fderiv ℝ F x.val y, DFunLike.congr_fun ed y⟩

open InteriorInverse in
theorem localCoordinates (hK : UniqueDiffOn ℝ K) (i : K → W.X)
    (hp : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z)
    (g : W.X → Euclidean n) (he : ∀ x, g (i x) = x.val)
    (hg : ∀ y, MapData.ManifoldContDiffToEuclideanAt ⊤ W.smooth.smoothStructure.val g y)
    (x : K) (hx : i x ∉ boundary W.smooth) :
    ∃ e : OpenPartialHomeomorph W.X (Euclidean n), i x ∈ e.source ∧
      EqOn g e e.source ∧ ∀ m (s : Set (Euclidean m)) (f : s → W.X) (t : s),
        f t ∈ e.source → ContinuousAt f t → (charts W.smooth s f t ↔ ambient g s f t) := by
  obtain ⟨c,hc,hm,hi⟩ := (show i x ∈ manifoldInterior W.smooth by
    rw [← compl_intrinsicBoundary]; exact hx)
  have hplot : charts W.smooth K i x := (hp x n K id x rfl).mp
    ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨V,hv,mv,F,hF,ef⟩ := hplot.2 c hc hm
  obtain ⟨U,hu,mu,H,hH,eh⟩ := (hg _).2 c hc hm
  have efx : F x.val = (c (i x)).val := ef.eq_of_nhds
  have inj : Function.Injective (fderiv ℝ H (c (i x)).val) := by
    rw [← efx]
    refine derivativeOnto hK x ((hF.contDiffAt (hv.mem_nhds mv)).differentiableAt (by simp))
      ((hH.contDiffAt (hu.mem_nhds (efx.symm ▸ mu))).differentiableAt (by simp)) ?_
    filter_upwards [ef,hplot.1.eventually eh] with z hz h
    exact (congrArg H hz).trans (h.trans (he z))
  obtain ⟨j,mj,ej,hj⟩ := Radial.smoothInverse hu hH mu inj
  let E := (ambientChart c).trans j
  have me : i x ∈ E.source := ⟨⟨hm,hi⟩,mj⟩
  obtain ⟨A,ha,oa,ma⟩ := mem_nhds_iff.mp eh
  refine ⟨E.restrOpen A oa,⟨me,ma⟩,?_,?_⟩
  · intro y hy
    exact (ha hy.2).symm.trans (congrFun ej (c y).val).symm
  intro m s f t hy hft
  have hcy : f t ∈ c.source := hy.1.1.1
  constructor
  · intro h
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp ((hg _).2 c hc hcy) h.1 rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun z => (c (f z)).val) t from
        h.2 c hc hcy)
  · intro h
    refine (DGlue.testChart W.smooth hc s f t hcy).mpr ⟨hft,?_⟩
    have mgt : g (f t) ∈ j.target := by
      rw [← ha hy.2,← ej]
      exact j.map_source hy.1.2
    obtain ⟨O,o,a,R,hR,hr⟩ := Radial.ambient_comp h j.open_target mgt hj
    refine ⟨O,o,a,R,hR,?_⟩
    filter_upwards [hr,hft.eventually ((E.restrOpen A oa).open_source.mem_nhds hy)]
      with z hz hze
    change R z.val = j.symm (g (f z)) at hz
    rw [hz,← ha hze.2,← ej]
    exact j.left_inv hze.1.2


/-- Compactness turns local injectivity into injectivity on a neighborhood. -/
private theorem shrinkInjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {S : Set X} (hs : IsCompact S) (g : X → Y) (hc : Continuous g)
    (hi : InjOn g S) (hl : ∀ x ∈ S, ∃ A ∈ 𝓝 x, InjOn g A) :
    ∃ A, IsOpen A ∧ S ⊆ A ∧ InjOn g A := by
  let P : Set (X × X) := {p | g p.1 = g p.2 → p.1 = p.2}
  have h : S ×ˢ S ⊆ interior P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases e : g x = g y
    · obtain rfl := show x = y from hi hx hy e
      obtain ⟨A,ha,hin⟩ := hl x hx
      exact mem_of_superset (prod_mem_nhds ha ha) fun _ hz => hin hz.1 hz.2
    · exact mem_of_superset ((isClosed_eq (hc.comp continuous_fst)
        (hc.comp continuous_snd)).isOpen_compl.mem_nhds e) (fun _ hz he => (hz he).elim)
  obtain ⟨A,B,oa,ob,sa,sb,hp⟩ := generalized_tube_lemma hs hs isOpen_interior h
  exact ⟨A ∩ B,oa.inter ob,subset_inter sa sb,
    fun x hx y hy => interior_subset (hp (show (x,y) ∈ A ×ˢ B from ⟨hx.1,hy.2⟩))⟩

theorem extendInteriorWith (hK : IsCompact K) (hd : UniqueDiffOn ℝ K) (i : K → W.X)
    (hi : IsEmbedding i)
    (hp : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z)
    (hb : ∀ x, i x ∉ boundary W.smooth)
    (g : W.X → Euclidean n) (he : ∀ x, g (i x) = x.val)
    (hg : ∀ y, MapData.ManifoldContDiffToEuclideanAt ⊤ W.smooth.smoothStructure.val g y) :
    ∃ (O : Set (Euclidean n)) (_ : IsOpen O) (inc : K ⊆ O) (j : O → W.X),
      openProduct (ambient Subtype.val) (charts W.smooth) j ∧
      (∀ x : K, j ⟨x.val,inc x.property⟩ = i x) ∧ ∀ z, g (j z) = z.val := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have cg := continuous_iff_continuousAt.mpr fun y => (hg y).1
  choose E hm eq test using fun x => localCoordinates (W := W) hd i hp g he hg x (hb x)
  obtain ⟨A,oa,sa,inj⟩ := shrinkInjective (isCompact_range hi.continuous) g cg (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [he,he] at h
    exact congrArg i (Subtype.ext h)) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(E x).open_source.mem_nhds (hm x), fun y hy z hz h =>
      (E x).injOn hy hz ((eq x hy).symm.trans (h.trans (eq x hz)))⟩)
  let B := A ∩ ⋃ x, (E x).source
  have ob : IsOpen B := oa.inter (isOpen_iUnion fun x => (E x).open_source)
  have mb (x) : i x ∈ B := ⟨sa (mem_range_self x),mem_iUnion.mpr ⟨x,hm x⟩⟩
  let G : B → Euclidean n := g ∘ Subtype.val
  have op : IsOpenMap G := by
    intro U hu
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp y.property.2
    refine ⟨(E x) '' ((E x).source ∩ Subtype.val '' U),?_,
      (E x).isOpen_image_source_inter (ob.isOpenMap_subtype_val _ hu),
      ⟨y.val,⟨hx,y,hy,rfl⟩,(eq x hx).symm⟩⟩
    rintro _ ⟨_,⟨hz,z,hz',rfl⟩,rfl⟩
    exact ⟨z,hz',eq x hz⟩
  have emb : IsOpenEmbedding G := .of_continuous_injective_isOpenMap
    (cg.comp continuous_subtype_val) (fun y z h => Subtype.ext
      (inj y.property.1 z.property.1 h)) op
  let e := emb.toIsEmbedding.toHomeomorph
  let j := Subtype.val ∘ e.symm
  have ret (x : range G) : g (j x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have inc : K ⊆ range G := fun y hy => ⟨⟨_,mb ⟨y,hy⟩⟩,he ⟨y,hy⟩⟩
  have oj : IsOpenEmbedding j := ob.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  refine ⟨range G,emb.isOpen_range,inc,j,⟨oj,?_⟩,?_,ret⟩
  · intro z m s f t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp (e.symm (f t)).property.2
    have h : ambient g s (j ∘ f) t ↔ ambient Subtype.val s f t := by
      unfold ambient
      rw [← Function.comp_assoc,show g ∘ j = Subtype.val from funext ret]
    by_cases cf : ContinuousAt f t
    · exact h.symm.trans (test x m s (j ∘ f) t hx
        (oj.continuous.continuousAt.comp cf)).symm
    · exact iff_of_false (by
        rintro ⟨U,o,u,l,hl,el⟩
        exact cf (IsEmbedding.subtypeVal.continuousAt_iff.mpr
          (((hl.continuousOn.continuousAt (o.mem_nhds u)).comp
            continuous_subtype_val.continuousAt).congr el)))
        (fun hh => cf (oj.toIsEmbedding.continuousAt_iff.mpr hh.1))
  · intro x
    exact inj (e.symm ⟨x.val,inc x.property⟩).property.1 (mb x).1
      ((ret _).trans (he x).symm)

theorem extendInterior (hK : IsCompact K) (hd : UniqueDiffOn ℝ K) (i : K → W.X)
    (hi : IsEmbedding i)
    (hp : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z)
    (hb : ∀ x, i x ∉ boundary W.smooth) :
    ∃ (O : Set (Euclidean n)) (_ : IsOpen O) (inc : K ⊆ O) (j : O → W.X),
      openProduct (ambient Subtype.val) (charts W.smooth) j ∧
      ∀ x : K, j ⟨x.val,inc x.property⟩ = i x := by
  obtain ⟨g,he,hg⟩ := inverseCoordinates (W := W) hK i hi hp
  obtain ⟨O,o,m,j,hj,ej,_⟩ := extendInteriorWith (W := W) hK hd i hi hp hb g he hg
  exact ⟨O,o,m,j,hj,ej⟩

end Coordinates

/-- Within a convex body, thicken a compact set using finitely many
closed balls. Every point of the resulting set admits unique derivatives. -/
private theorem compactPatch {n : ℕ} {P S U : Set (Euclidean n)}
    (cp : IsCompact P) (cv : Convex ℝ P) (ip : (interior P).Nonempty)
    (cs : IsCompact S) (sp : S ⊆ P) (ou : IsOpen U) (su : S ⊆ U) :
    ∃ K V, IsCompact K ∧ UniqueDiffOn ℝ K ∧ IsOpen V ∧ S ⊆ V ∧
      P ∩ V ⊆ K ∧ K ⊆ P ∩ U := by
  choose r hr sub using fun x : S =>
    Metric.nhds_basis_closedBall.mem_iff.mp (ou.mem_nhds (su x.property))
  obtain ⟨F,hF⟩ := cs.elim_finite_subcover (fun x : S => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball) (fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hr _)⟩)
  let D := fun x : S => P ∩ Metric.closedBall x.val (r x)
  let K := ⋃ x ∈ F, D x
  refine ⟨K,_, F.isCompact_biUnion (fun _ _ => cp.inter_right Metric.isClosed_closedBall),
    ?_,isOpen_biUnion (fun _ _ => Metric.isOpen_ball),hF,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp hy
    have h : x.val ∈ closure (interior P) := by
      rw [cv.closure_interior_eq_closure_of_nonempty_interior ip]
      exact subset_closure (sp x.property)
    obtain ⟨z,hz,iz⟩ := mem_closure_iff_nhds.mp h _ (Metric.ball_mem_nhds _ (hr x))
    have ne : (interior (D x)).Nonempty := by
      unfold D; rw [interior_inter]
      exact ⟨z,iz,mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)⟩
    exact (uniqueDiffOn_convex (cv.inter (convex_closedBall _ _)) ne y m).mono
      (fun _ hy => mem_iUnion₂.mpr ⟨x,hx,hy⟩)
  · rintro y ⟨yp,yv⟩
    obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp yv
    exact mem_iUnion₂.mpr ⟨x,hx,yp,Metric.ball_subset_closedBall m⟩
  · intro y hy
    obtain ⟨x,_,m⟩ := mem_iUnion₂.mp hy
    exact ⟨m.1,sub x m.2⟩

theorem blockInterior (T : Trace a C) (p : Handle k q) (hp : ‖p.2.val‖ < 1) :
    T.step.glue.block p ∉ boundary C.W.smooth := by
  intro h
  have hm : (⟨_,h⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
    C.cover.symm ▸ mem_univ _
  rcases hm with ⟨x,hx⟩ | ⟨y,hy⟩
  · have e : C.incoming.map x = T.step.glue.block p := congrArg Subtype.val hx
    rw [← T.bottom] at e
    obtain ⟨w,hw,_⟩ := (markMeet T (x,0) p).mp e
    exact one_ne_zero (congrArg Prod.snd hw)
  · have e : C.outgoing.map y = T.step.glue.block p := congrArg Subtype.val hy
    obtain ⟨z,rfl⟩ := T.step.endMap.quotientMap.surjective y
    cases z with
    | inr z =>
      rw [Sum.elim_inr,T.step.newEnd] at e
      obtain rfl := T.step.glue.blockEmb.injective e
      exact hp.ne z.1.property
    | inl z =>
      rw [Sum.elim_inl,T.step.oldEnd,T.level] at e
      obtain ⟨w,hw,rfl⟩ := (markMeet T (z.val,1) p).mp e
      exact z.property ⟨w,hp,congrArg Prod.fst hw⟩


def boxCoord (A : (V k × V q) ≃L[ℝ] Euclidean (d+1)) (p : Handle k q) :=
  A (p.1.val,p.2.val)

private theorem boxGeometry (A : (V k × V q) ≃L[ℝ] Euclidean (d+1)) :
    IsEmbedding (boxCoord A) ∧ Convex ℝ (range (boxCoord A)) ∧
      (interior (range (boxCoord A))).Nonempty := by
  let f := boxCoord A
  have ef : IsEmbedding f := A.toHomeomorph.isEmbedding.comp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  have eq : range f = A '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(p.1.val,p.2.val),by
        rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
        exact max_le p.1.property p.2.property,rfl⟩
    · rintro ⟨⟨x,y⟩,hm,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hm
      exact ⟨(⟨x,hm.1⟩,⟨y,hm.2⟩),rfl⟩
  have cv : Convex ℝ (range f) := by
    rw [eq]
    exact (convex_closedBall (0 : V k × V q) 1).linear_image A.toLinearEquiv.toLinearMap
  have ip : (interior (range f)).Nonempty := by
    rw [eq]
    exact ⟨A 0,interior_maximal (image_mono Metric.ball_subset_closedBall)
      (A.toHomeomorph.isOpenMap _ Metric.isOpen_ball)
      (mem_image_of_mem _ (Metric.mem_ball_self zero_lt_one))⟩
  exact ⟨ef,cv,ip⟩

private theorem boxPlots (T : Trace a C) (A : (V k × V q) ≃L[ℝ] Euclidean (d+1))
    {K : Set (Euclidean (d+1))} (l : K → Handle k q) (hl : ∀ x, boxCoord A (l x) = x.val)
    (gl : ∀ x, T.step.glue.block (l x) ∉ closure T.step.glue.rounding.zone)
    (z) : matchesAt (ambient Subtype.val) (charts C.W.smooth) (T.step.glue.block ∘ l) z := by
    intro n s p t ht
    have mz := gl (p t)
    refine Iff.trans ?_ (blockOutside T (l (p t)) (fun h => mz (subset_closure h))
      n s (l ∘ p) t rfl)
    have coord (x : K) : ((l x).1.val,(l x).2.val) = A.symm x.val :=
      A.injective (by rw [A.apply_symm_apply]; exact hl x)
    constructor
    · intro h
      have m := Radial.ambient_comp h isOpen_univ (mem_univ _) A.symm.contDiff.contDiffOn
      unfold handlePlots ambient
      simpa only [ambient,Function.comp_def,coord] using m
    · intro h
      have m := Radial.ambient_comp h isOpen_univ (mem_univ _) A.contDiff.contDiffOn
      simpa only [ambient,Function.comp_def,coord,A.apply_symm_apply] using m

/-- A single smooth extension on a neighborhood of any compact portion
of the unmodified block in the interior of the trace. -/
theorem blockPatch (T : Trace a C) (A : (V k × V q) ≃L[ℝ] Euclidean (d+1))
    (S : Set (Handle k q)) (hs : IsCompact S)
    (hf : ∀ p ∈ S, ‖p.2.val‖ < 1)
    (hz : ∀ p ∈ S, T.step.glue.block p ∉ closure T.step.glue.rounding.zone) :
    ∃ (O : Set (Euclidean (d+1))) (_ : IsOpen O) (_ : boxCoord A '' S ⊆ O)
      (j : O → C.W.X), openProduct (ambient Subtype.val) (charts C.W.smooth) j ∧
      ∀ p (m : boxCoord A p ∈ O), j ⟨_,m⟩ = T.step.glue.block p := by
  let f := boxCoord A
  obtain ⟨ef,cv,ip⟩ := boxGeometry A
  have cp := isCompact_range ef.continuous
  let good := {p : Handle k q | ‖p.2.val‖ < 1} ∩
    T.step.glue.block ⁻¹' (closure T.step.glue.rounding.zone)ᶜ
  have og : IsOpen good := (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm
    continuous_const).inter (isClosed_closure.isOpen_compl.preimage T.step.glue.blockEmb.continuous)
  obtain ⟨U,ou,eu⟩ := ef.isInducing.isOpen_iff.mp og
  obtain ⟨K,B,hk,hd,ob,sb,pb,ku⟩ := compactPatch cp cv ip (hs.image ef.continuous)
    (image_subset_range _ _) ou (by
      rintro _ ⟨p,hp,rfl⟩
      change p ∈ f ⁻¹' U
      rw [eu]
      exact ⟨hf p hp,hz p hp⟩)
  choose l hl using fun x : K => (ku x.property).1
  have el : f ∘ l = Subtype.val := funext hl
  have il : IsEmbedding l := ef.of_comp_iff.mp (el.symm ▸ IsEmbedding.subtypeVal)
  have gl (x : K) : l x ∈ good := by
    rw [← eu,mem_preimage,hl]
    exact (ku x.property).2
  have pp := boxPlots T A l hl (fun y => (gl y).2)
  obtain ⟨O,oo,inc,j,hj,ej⟩ := extendInterior (W := C.W) hk hd _
    (T.step.glue.blockEmb.comp il) pp (fun y => blockInterior T (l y) (gl y).1)
  have sub : f '' S ⊆ O ∩ B := fun x hx =>
    ⟨inc (pb ⟨image_subset_range _ _ hx,sb hx⟩),sb hx⟩
  let r := Set.inclusion (show O ∩ B ⊆ O from inter_subset_left)
  have er : IsOpenEmbedding r :=
    .of_comp _ oo.isOpenEmbedding_subtypeVal (oo.inter ob).isOpenEmbedding_subtypeVal
  refine ⟨O ∩ B,oo.inter ob,sub,j ∘ r,⟨hj.1.comp er,?_⟩,?_⟩
  · intro z n s p t _
    exact hj.2 _ n s (r ∘ p) t rfl
  · intro p m
    let x : K := ⟨f p,pb ⟨mem_range_self p,m.2⟩⟩
    exact (ej x).trans (congrArg T.step.glue.block (ef.injective (hl x)))

section Cap
variable {b : Framing L k 0}

theorem capInterior (T : Trace b C) (p : Handle k 0) :
    T.step.glue.block p ∉ boundary C.W.smooth := by
  apply blockInterior
  rw [Subsingleton.elim p.2.val 0]
  simp

/-- Extend the full cap to an open disk chart, with the given disk
parametrization unchanged on the closed unit ball. -/
theorem capChart (T : Trace b C) :
    ∃ (O : Set (V k)) (_ : IsOpen O) (inc : ∀ p : Handle k 0, p.1.val ∈ O)
      (j : O → C.W.X), openProduct (ambient Subtype.val) (charts C.W.smooth) j ∧
      ∀ p, j ⟨p.1.val,inc p⟩ = T.step.glue.block p := by
  let A : V k ≃L[ℝ] Euclidean (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      have dim := b.dim
      simp [V,Euclidean,ModelData.Euclidean]
      omega)
  let K := {y : Euclidean (d+1) | ‖A.symm y‖ ≤ 1}
  have hk : K = A '' Metric.closedBall 0 1 := by
    ext y
    rw [A.image_eq_preimage_symm]
    simp [K,Metric.mem_closedBall]
  have compact : IsCompact K := hk ▸ (isCompact_closedBall _ _).image A.continuous
  have hd : UniqueDiffOn ℝ K := by
    apply uniqueDiffOn_convex
    · rw [hk]
      exact (convex_closedBall (0 : V k) 1).linear_image A.toLinearEquiv.toLinearMap
    · refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact mem_of_superset ((isOpen_lt A.symm.continuous.norm continuous_const).mem_nhds
        (show ‖A.symm 0‖ < 1 by simp)) (fun x h => show ‖A.symm x‖ ≤ 1 from le_of_lt h)
  let l : K → Handle k 0 := fun y => (⟨A.symm y.val,y.property⟩,⟨0,by simp⟩)
  have emb : IsEmbedding l := by
    apply IsEmbedding.of_comp (g := fun p : Handle k 0 => p.1.val)
      (by unfold l; fun_prop) (continuous_subtype_val.comp continuous_fst)
    exact A.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have lp (z) : matchesAt (ambient Subtype.val) (handlePlots k 0) l z := by
    intro n s f x hx
    constructor
    · intro h
      exact Radial.ambient_comp h isOpen_univ (mem_univ _)
        (A.symm.contDiff.prodMk (contDiff_const (c := (0 : V 0)))).contDiffOn
    · intro h
      have g := Radial.ambient_comp h isOpen_univ (mem_univ _)
        (A.contDiff.comp (contDiff_fst (E := V k) (F := V 0))).contDiffOn
      unfold ambient at g ⊢
      simpa only [Function.comp_def,l,A.apply_symm_apply] using g
  have pp (z) : matchesAt (ambient Subtype.val) (charts C.W.smooth)
      (T.step.glue.block ∘ l) z := by
    intro n s f x hx
    exact (lp z n s f x hx).trans
      (blockOutside T _ (outsideZone T (.inr rfl) _) n s (l ∘ f) x rfl)
  obtain ⟨U,ou,iu,j,hj,ej⟩ := extendInterior (W := C.W) compact hd _
    (T.step.glue.blockEmb.comp emb) pp (fun y => capInterior T (l y))
  let O := A ⁻¹' U
  have inc (p : Handle k 0) : p.1.val ∈ O := iu (by
    change ‖A.symm (A p.1.val)‖ ≤ 1
    rw [A.symm_apply_apply]
    exact p.1.property)
  let J : O → U := fun y => ⟨A y.val,y.property⟩
  have oj : IsOpenEmbedding J := by
    apply IsOpenEmbedding.of_comp J ou.isOpenEmbedding_subtypeVal
    exact A.toHomeomorph.isOpenEmbedding.comp (ou.preimage A.continuous).isOpenEmbedding_subtypeVal
  refine ⟨O,ou.preimage A.continuous,inc,j ∘ J,⟨hj.1.comp oj,?_⟩,?_⟩
  · intro z n s f x hx
    refine Iff.trans ?_ (hj.2 _ n s (J ∘ f) x rfl)
    constructor
    · exact fun h => Radial.ambient_comp h isOpen_univ (mem_univ _) A.contDiff.contDiffOn
    · intro h
      have g := Radial.ambient_comp h isOpen_univ (mem_univ _) A.symm.contDiff.contDiffOn
      unfold ambient at g ⊢
      simpa only [Function.comp_def,J,A.symm_apply_apply] using g
  · intro p
    let y : K := ⟨A p.1.val,by
      change ‖A.symm (A p.1.val)‖ ≤ 1
      rw [A.symm_apply_apply]
      exact p.1.property⟩
    have e : l y = p := Prod.ext (Subtype.ext (A.symm_apply_apply _)) (Subsingleton.elim _ _)
    exact (ej y).trans (congrArg T.step.glue.block e)

private theorem restrictChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {O P : Set E} (o : IsOpen O) (p : IsOpen P)
    (h : P ⊆ O) {i : O → C.W.X} (hi : openProduct (ambient Subtype.val) (charts C.W.smooth) i) :
    openProduct (ambient Subtype.val) (charts C.W.smooth) (i ∘ Set.inclusion h) := by
  refine ⟨hi.1.comp (.of_comp _ o.isOpenEmbedding_subtypeVal p.isOpenEmbedding_subtypeVal),?_⟩
  intro z n s f x _
  exact hi.2 _ n s (Set.inclusion h ∘ f) x rfl

/-- Across any compact part of the attaching wall separated from the
two rounded regions, compare by a single ambient chart change. This
comparison preserves the block on a relative neighborhood of that part. -/
theorem blockLocalComparison (T : Trace a C) (U : Trace a D)
    (S : Set (Handle k q)) (hs : IsCompact S) (ne : S.Nonempty)
    (hf : ∀ p ∈ S, ‖p.2.val‖ < 1)
    (ht : ∀ p ∈ S, T.step.glue.block p ∉ closure T.step.glue.rounding.zone)
    (hu : ∀ p ∈ S, U.step.glue.block p ∉ closure U.step.glue.rounding.zone) :
    ∃ G : OpenPartialHomeomorph C.W.X D.W.X,
      (∀ z ∈ S, ∀ᶠ p in 𝓝 z, T.step.glue.block p ∈ G.source ∧
        G (T.step.glue.block p) = U.step.glue.block p) ∧
      ∀ y ∈ G.source, localMatch C D G y := by
  let Lc : (V k × V q) ≃L[ℝ] Euclidean (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [V,Euclidean,ModelData.Euclidean,Module.finrank_prod,a.dim])
  obtain ⟨A,oa,ma,i,hi,ei⟩ := blockPatch T Lc S hs hf ht
  obtain ⟨B,ob,mb,j,hj,ej⟩ := blockPatch U Lc S hs hf hu
  have inc := subset_inter ma mb
  have cc : Continuous (boxCoord Lc) :=
    Lc.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let P := A ∩ B
  let I := i ∘ Set.inclusion (show P ⊆ A from inter_subset_left)
  let J := j ∘ Set.inclusion (show P ⊆ B from inter_subset_right)
  have hI := restrictChart (C := C) oa (oa.inter ob) inter_subset_left hi
  have hJ := restrictChart (C := D) ob (oa.inter ob) inter_subset_right hj
  let : Nonempty P := (ne.image _ |>.mono inc).to_subtype
  let E := hI.1.toOpenPartialHomeomorph I
  let F := hJ.1.toOpenPartialHomeomorph J
  let G := E.symm.trans F
  have center (x : P) : I x ∈ G.source ∧ G (I x) = J x := by
    have m : x ∈ E.source := mem_univ _
    refine ⟨⟨E.map_source m,mem_univ _⟩,?_⟩
    exact congrArg F (E.left_inv m)
  refine ⟨G,?_,?_⟩
  · intro z hz
    filter_upwards [cc.continuousAt (x := z) ((oa.inter ob).mem_nhds
      (inc (mem_image_of_mem _ hz)))] with p hp
    let x : P := ⟨boxCoord Lc p,hp⟩
    rw [← ei p hp.1,← ej p hp.2]
    exact center x
  · intro y hy
    have m : y ∈ range I := ⟨E.symm y,E.right_inv hy.1⟩
    obtain ⟨x,rfl⟩ := m
    exact localComparisonAt (C := C) (D := D) (i := I) (j := J) G
      (fun z => (center z).2) x (hI.2 x) (hJ.2 x)
      (hI.1.isOpen_range.mem_nhds (mem_range_self x)) hI.1.injective


theorem capLocalDisk (T : Trace b C) (U : Trace b D) :
    ∃ G : OpenPartialHomeomorph C.W.X D.W.X,
      (∀ p, T.step.glue.block p ∈ G.source ∧ G (T.step.glue.block p) = U.step.glue.block p) ∧
      ∀ y ∈ G.source, localMatch C D G y := by
  have nozone {E : Cobordism L M} (V : Trace b E) : V.step.glue.rounding.zone = ∅ :=
    eq_empty_of_forall_notMem (outsideZone V (.inr rfl))
  let z : Handle k 0 := (⟨0,by simp⟩,⟨0,by simp⟩)
  obtain ⟨G,m,h⟩ := blockLocalComparison T U univ isCompact_univ ⟨z,mem_univ _⟩
    (fun p _ => by rw [Subsingleton.elim p.2.val 0]; simp)
    (by simp [nozone T]) (by simp [nozone U])
  exact ⟨G,fun p => (m p (mem_univ _)).self_of_nhds,h⟩

private theorem localMatch.congr {g h : C.W.X → D.W.X} {z : C.W.X}
    (a : localMatch C D g z) (e : g =ᶠ[𝓝 z] h) : localMatch C D h z := by
  rintro n s f x rfl hc
  exact (a n s f x rfl hc).trans (DGlue.chartsCongr _ (e.comp_tendsto hc))

/-- In the original quotient coordinates correct the parametrization on
a neighborhood of the whole disk, using the identity near the outgoing end. -/
theorem capAdjustment (T : Trace b C) (U : Trace b D) (e : C.W.X ≃ₜ D.W.X)
    (ec : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (eb : ∀ p, e (T.step.glue.block p) = U.step.glue.block p) :
    ∃ H : OpenPartialHomeomorph C.W.X C.W.X,
      (∀ p, T.step.glue.block p ∈ H.source ∧ H (T.step.glue.block p) = T.step.glue.block p) ∧
      (∀ x, T.step.glue.old (T.top.map x) ∈ H.source ∧
        H (T.step.glue.old (T.top.map x)) = T.step.glue.old (T.top.map x)) ∧
      ∀ y ∈ H.source, localMatch C D (e ∘ H) y := by
  classical
  have := C.W.smooth.topologicalManifold.hausdorff
  have := C.compact
  have : CompactSpace M.X := M.closed.1
  have hdis : Disjoint (range T.step.glue.block) (range C.outgoing.map) := by
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨x,hx⟩
    exact capInterior T p (hx ▸ (C.outgoing.incl x).property)
  have co : Continuous C.outgoing.map :=
    continuous_iff_continuousAt.mpr fun x => (DGlue.faceSmooth C.outgoing x).1
  obtain ⟨A,B,oa,ob,sa,sb,dis⟩ := normal_separation
    (isCompact_range T.step.glue.blockEmb.continuous).isClosed
    (isCompact_range co).isClosed hdis
  obtain ⟨G,hg,hs⟩ := capLocalDisk T U
  let R := G.transHomeomorph e.symm
  let S := R.restrOpen (A ∩ (R.source ∩ R ⁻¹' A)) (oa.inter (R.isOpen_inter_preimage oa))
  let J := OpenPartialHomeomorph.ofSet B ob
  have ds : Disjoint S.source J.source :=
    dis.mono_left (fun _ h => h.2.1)
  have dt : Disjoint S.target J.target := by
    refine dis.mono_left ?_
    intro y hy
    have h : S (S.symm y) ∈ A := (S.map_target hy).2.2.2
    rwa [S.right_inv hy] at h
  let H := S.disjointUnion J ds dt
  have eS (y) (hy : y ∈ S.source) : H y = R y := by
    change S.source.piecewise S J y = _
    exact Set.piecewise_eq_of_mem _ _ _ hy
  have eB (y) (hy : y ∈ B) : H y = y := by
    change S.source.piecewise S J y = _
    exact Set.piecewise_eq_of_notMem _ _ _ (fun h => disjoint_left.mp ds h hy)
  have fix (p) : T.step.glue.block p ∈ H.source ∧ H (T.step.glue.block p) = T.step.glue.block p := by
    have h : R (T.step.glue.block p) = T.step.glue.block p :=
      (congrArg e.symm (hg p).2).trans ((congrArg e.symm (eb p).symm).trans
        (e.symm_apply_apply _))
    have m := sa (mem_range_self p)
    have hr : T.step.glue.block p ∈ R.source := (hg p).1
    have ms : T.step.glue.block p ∈ S.source :=
      ⟨hr,m,hr,show R (T.step.glue.block p) ∈ A from h.symm ▸ m⟩
    exact ⟨Or.inl ms,(eS _ ms).trans h⟩
  refine ⟨H,fix,?_,?_⟩
  · intro x
    by_cases h : x ∈ complement b
    · have m : T.step.glue.old (T.top.map x) ∈ B :=
        sb ⟨_,T.step.oldEnd ⟨x,h⟩⟩
      exact ⟨Or.inr m,eB _ m⟩
    obtain ⟨w,_,rfl⟩ := not_not.mp h
    rw [(T.step.glue.meet (T.top.map (b.a w)) _).mpr ⟨w,rfl,rfl⟩]
    exact fix _
  · rintro y (hy|hy)
    · apply (hs y hy.1).congr
      filter_upwards [S.open_source.mem_nhds hy] with z hz
      exact (e.apply_symm_apply (G z)).symm.trans (congrArg e (eS z hz).symm)
    · have hn : y ∉ range T.step.glue.block := fun h => disjoint_left.mp dis (sa h) hy
      obtain ⟨p,rfl⟩ := (traceCover T y).resolve_right hn
      have hw (w) (h : (b.a w,(1:unitInterval)) = p) : False :=
        hn ⟨wall w,((markMeet T _ _).mpr ⟨w,h,rfl⟩).symm⟩
      have lm : localMatch C D e ((T.step.glue.old ∘ T.parametrization) p) :=
        fun n s f x hx _ => comparisonOnCylinder T U e ec p hw
          (outsideZone T (.inr rfl) _) (outsideZone U (.inr rfl) _) n s f x hx
      apply lm.congr
      filter_upwards [ob.mem_nhds hy] with z hz
      exact congrArg e (eB z hz).symm

private theorem transportOld (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (ec : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (x : T.cylinder.X) (hz : e (T.step.glue.old x) ∉ U.step.glue.rounding.zone) :
    matchesAt (charts T.cylinder.smooth) (charts D.W.smooth) (e ∘ T.step.glue.old) x := by
  obtain ⟨p,rfl⟩ := T.product.2 x
  rw [ec] at hz
  apply throughOpen (C := D) T.product.1 (e.isEmbedding.comp T.step.glue.oldEmb)
    (fun _ _ _ _ _ h => DGlue.chartsCongr _ h) (fun _ _ _ _ h => h.1) p
  rw [show (e ∘ T.step.glue.old) ∘ T.parametrization = U.step.glue.old ∘ U.parametrization
    from funext ec]
  intro n s f t h
  exact (U.product.1.2 p n s f t h).trans
    (cylinderOutside U _ hz n s (U.parametrization ∘ f) t (congrArg U.parametrization h))

/-- A homeomorphism preserving the embedded subspace induces an open
embedding on each open patch of that subspace in its source. -/
private theorem inducePatch {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {i : X → Y} (hi : IsEmbedding i)
    (H : OpenPartialHomeomorph Y Y) (hH : ∀ y ∈ H.source, H y ∈ range i ↔ y ∈ range i)
    {l : Z → X} (hl : IsOpenEmbedding l) (hm : ∀ z, i (l z) ∈ H.source) :
    ∃ j : Z → X, IsOpenEmbedding j ∧ ∀ z, i (j z) = H (i (l z)) := by
  choose j hj using fun z => (hH _ (hm z)).mpr (mem_range_self (l z))
  refine ⟨j,.of_continuous_injective_isOpenMap ?_ ?_ ?_,hj⟩
  · apply hi.isInducing.continuous_iff.mpr
    rw [show i ∘ j = H ∘ i ∘ l from funext hj]
    exact H.continuousOn.comp_continuous (hi.continuous.comp hl.continuous) hm
  · intro x y h
    exact hl.injective (hi.injective (H.injOn (hm x) (hm y)
      ((hj x).symm.trans ((congrArg i h).trans (hj y)))))
  · intro A ha
    obtain ⟨B,ob,hb⟩ := hi.isInducing.isOpen_iff.mp (hl.isOpenMap A ha)
    rw [hi.isInducing.isOpen_iff]
    refine ⟨_,H.isOpen_image_source_inter ob,?_⟩
    ext x
    constructor
    · rintro ⟨y,⟨hy,my⟩,ey⟩
      obtain ⟨u,rfl⟩ := (hH y hy).mp ⟨x,ey.symm⟩
      obtain ⟨z,hz,rfl⟩ := (show u ∈ l '' A by rw [← hb]; exact my)
      exact ⟨z,hz,hi.injective ((hj z).trans ey)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨hm z,show l z ∈ i ⁻¹' B by rw [hb]; exact mem_image_of_mem l hz⟩,(hj z).symm⟩

private theorem oldInvariant (T : Trace a C) (H : OpenPartialHomeomorph C.W.X C.W.X)
    (hf : ∀ p, T.step.glue.block p ∈ H.source ∧ H (T.step.glue.block p) = T.step.glue.block p)
    (y) (hy : y ∈ H.source) :
    H y ∈ range T.step.glue.old ↔ y ∈ range T.step.glue.old := by
  by_cases h : H y ∈ range T.step.glue.block
  · obtain ⟨p,hp⟩ := h
    have eq := H.injOn (hf p).1 hy ((hf p).2.trans hp)
    rw [← eq,(hf p).2]
  have h' : y ∉ range T.step.glue.block := by
    rintro ⟨p,rfl⟩
    exact h ⟨p,(hf p).2.symm⟩
  exact iff_of_true (range_comp_subset_range _ _ ((traceCover T _).resolve_right h))
    (range_comp_subset_range _ _ ((traceCover T _).resolve_right h'))

open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

private theorem topCollar (T : Trace a C) :
    Nonempty (Collar L.smooth T.cylinder T.top.map) := by
  obtain ⟨J⟩ := DCollar.allDimensions T.cylinder
  obtain ⟨K,_⟩ := DCollar.restrict (convertCollar J T.top.induced)
    L.toBody T.top.incl T.top.embedding T.top.components.isOpen
  exact ⟨K⟩


/-- Pull a short cylinder collar through the local correction. -/
theorem correctedCollar (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (ec : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (H : OpenPartialHomeomorph C.W.X C.W.X)
    (hf : ∀ p, T.step.glue.block p ∈ H.source ∧ H (T.step.glue.block p) = T.step.glue.block p)
    (ht : ∀ x, T.step.glue.old (T.top.map x) ∈ H.source ∧
        H (T.step.glue.old (T.top.map x)) = T.step.glue.old (T.top.map x))
    (hs : ∀ y ∈ H.source, localMatch C D (e ∘ H) y)
    (fixed : ∀ y ∈ H.source, y ∈ T.step.glue.rounding.zone ∨
      e (H y) ∈ U.step.glue.rounding.zone → ⇑H =ᶠ[𝓝 y] id) :
    ∃ c j : Collar L.smooth T.cylinder T.top.map,
      ∀ x (s : Ico (0:ℝ) j.width) (t : Ico (0:ℝ) c.width), s.val = t.val →
        T.step.glue.old (j.j (x,s)) = H (T.step.glue.old (c.j (x,t))) := by
  obtain ⟨J⟩ := topCollar T
  have : CompactSpace L.toBody.X := L.closed.1
  let i := T.step.glue.old
  have hi : IsEmbedding i := T.step.glue.oldEmb
  obtain ⟨A,oa,ea⟩ := hi.isInducing.isOpen_iff.mp J.product.1.isOpen_range
  let B := i ⁻¹' (H.source ∩ H ⁻¹' A)
  have ob : IsOpen B := (H.isOpen_inter_preimage oa).preimage hi.continuous
  have sb : range T.top.map ⊆ B := by
    rintro _ ⟨x,rfl⟩
    refine ⟨(ht x).1,?_⟩
    change H (T.step.glue.old (T.top.map x)) ∈ A
    rw [(ht x).2]
    change T.top.map x ∈ i ⁻¹' A
    rw [ea]
    exact ⟨_,J.base x⟩
  obtain ⟨r,hr,sh⟩ := DCollar.shorten (X := L.toBody) J ob sb
  obtain ⟨c,_,sc,_⟩ := sh r hr le_rfl
  have mc (p) : i (c.j p) ∈ H.source := (sc (mem_range_self p)).1
  obtain ⟨j,hj,ej⟩ := inducePatch hi H (oldInvariant T H hf) c.product.1 mc
  have base (x) : j (x,⟨0,le_rfl,c.pos⟩) = T.top.map x := by
    apply hi.injective
    rw [ej,c.base]
    exact (ht x).2
  have inward (p) : j p ∈ boundary T.cylinder.smooth ↔ p.2.val = 0 := by
    constructor
    · intro h
      have m : j p ∈ range J.j := by
        rw [← ea]
        change i (j p) ∈ A
        rw [ej]
        exact (sc (mem_range_self p)).2
      obtain ⟨⟨x,t⟩,eq⟩ := m
      have h0 : t.val = 0 := (J.inward _).mp (eq.symm ▸ h)
      have eq' : j p = T.top.map x := by
        rw [← eq,show t = ⟨0,le_rfl,J.pos⟩ from Subtype.ext h0,J.base]
      exact congrArg (fun z : L.X × Ico (0:ℝ) c.width => z.2.val)
        (hj.injective (eq'.trans (base x).symm))
    · intro h
      rw [show p = (p.1,⟨0,le_rfl,c.pos⟩) from Prod.ext rfl (Subtype.ext h),base]
      exact (T.top.incl _).property
  have prod : openProduct (pair (charts L.smooth) (ambient Subtype.val))
      (charts T.cylinder.smooth) j := by
    refine ⟨hj,?_⟩
    intro p n s f x hx
    refine (c.product.2 p n s f x hx).trans ?_
    by_cases hc : ContinuousAt f x
    · have ca := c.product.1.continuous.continuousAt.comp hc
      by_cases hz : i (c.j (f x)) ∈ T.step.glue.rounding.zone ∨
          e (H (i (c.j (f x)))) ∈ U.step.glue.rounding.zone
      · have he : j ∘ f =ᶠ[𝓝 x] c.j ∘ f := by
          filter_upwards [(hi.continuous.continuousAt.comp ca).eventually
            (fixed _ (mc (f x)) hz)] with z hz'
          exact hi.injective ((ej (f z)).trans hz')
        exact DGlue.chartsCongr _ he.symm
      have ma := cylinderOutside T _ (fun h => hz (.inl h)) n s (c.j ∘ f) x rfl
      have mb := hs _ (mc (f x)) n s (i ∘ c.j ∘ f) x rfl (hi.continuous.continuousAt.comp ca)
      have md := transportOld T U e ec (j (f x)) (by
        change e (i (j (f x))) ∉ _
        rw [ej]
        exact fun h => hz (.inr h)) n s (j ∘ f) x rfl
      have eq : (e ∘ H) ∘ i ∘ c.j ∘ f = (e ∘ T.step.glue.old) ∘ j ∘ f :=
        funext fun z => congrArg e (ej (f z)).symm
      rw [eq] at mb
      exact ma.trans (mb.trans md.symm)
    exact iff_of_false (fun h => hc (c.product.1.toIsEmbedding.continuousAt_iff.mpr h.1))
      (fun h => hc (hj.toIsEmbedding.continuousAt_iff.mpr h.1))
  refine ⟨c,⟨c.width,c.pos,j,base,inward,prod⟩,?_⟩
  intro x s t h
  obtain rfl : (s : Ico (0:ℝ) c.width) = t := Subtype.ext h
  exact ej _

theorem cap (T : Trace b C) (U : Trace b D)
    (hk : T.step.endMap.keep = U.step.endMap.keep)
    (hi : T.step.endMap.insert = U.step.endMap.insert) :
    ∃ e : C.W.X ≃ₜ D.W.X,
      (∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) ∧
      (∀ x, e (C.incoming.map x) = D.incoming.map x) ∧
      (∀ y, e (C.outgoing.map y) = D.outgoing.map y) := by
  obtain ⟨e,_,_,ec,eb⟩ := markedHomeomorph T U hk hi
  obtain ⟨H,hf,ht,hs⟩ := capAdjustment T U e ec eb
  obtain ⟨c,j,hj⟩ := correctedCollar T U e ec H hf ht hs
    (fun _ _ h => (h.elim (outsideZone T (.inr rfl) _) (outsideZone U (.inr rfl) _)).elim)
  apply capFromCollars T U hk hi c j (e ∘ H) (fun w => hs _ (ht _).1)
  · intro p
    rw [Function.comp_apply,(hf p).2,eb]
  · intro x s t h p hp
    rw [Function.comp_apply,← hj x s t h,← hp,ec]

end Cap

/-- Both closed rounding regions viewed in the first body. -/
def protectedSet (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X) :=
  closure T.step.glue.rounding.zone ∪ (e ⁻¹' closure U.step.glue.rounding.zone)

theorem rimInZone (T : Trace a C) (z : Rim k q) :
    T.step.glue.block (wall (rim z)) ∈ T.step.glue.rounding.zone := by
  let R := T.step.glue.rounding
  have hr := R.pos.trans R.small
  let p : quadrant R.radius := ⟨(0,0),by simp [quadrant,square,hr]⟩
  have eq := R.blockChart (z,p)
  rw [R.center (z,p) rfl] at eq
  rw [eq]
  refine ⟨_,?_,rfl⟩
  let v : angle R.radius := ⟨(0,0),by simp [angle,square,hr]⟩
  change (R.change.symm (R.change v)).val ∈ square R.support
  rw [Homeomorph.symm_apply_apply]
  simp [v,square,R.pos]

/-- The complement of the already smooth neighborhood on the wall lies
in a single comparison chart, including in the positive-index case. -/
theorem residualChart (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (eb : ∀ z, e (T.step.glue.block z) = U.step.glue.block z)
    {O : Set C.W.X} (ho : IsOpen O) (sub : protectedSet T U e ⊆ O)
    (ne : ∃ w, T.step.glue.block (wall w) ∉ O) :
    ∃ G : OpenPartialHomeomorph C.W.X D.W.X,
      (∀ w, T.step.glue.block (wall w) ∉ O →
        ∀ᶠ p in 𝓝 (wall w), T.step.glue.block p ∈ G.source ∧
          G (T.step.glue.block p) = U.step.glue.block p) ∧
      ∀ y ∈ G.source, localMatch C D G y := by
  let S := {p : Handle k q | ‖p.1.val‖ = 1} ∩ T.step.glue.block ⁻¹' Oᶜ
  have cs : IsCompact S := ((isClosed_eq
    (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
    (ho.isClosed_compl.preimage T.step.glue.blockEmb.continuous)).isCompact
  have mw (w) (h : T.step.glue.block (wall w) ∉ O) : wall w ∈ S := ⟨w.1.property,h⟩
  obtain ⟨w,hw⟩ := ne
  obtain ⟨G,hg,hm⟩ := blockLocalComparison T U S cs ⟨_,mw w hw⟩ (by
    intro p hp
    refine lt_of_le_of_ne p.2.property fun eq => hp.2 (sub (.inl (subset_closure ?_)))
    exact rimInZone T (⟨p.1.val,hp.1⟩,⟨p.2.val,eq⟩)) (fun _ hp h => hp.2 (sub (.inl h)))
    (fun p hp h => hp.2 (sub (.inr (show e (T.step.glue.block p) ∈
      closure U.step.glue.rounding.zone by rw [eb]; exact h))))
  exact ⟨G,fun v hv => hg _ (mw v hv),hm⟩

/-- A cylinder reparametrization supported off both rounding regions
preserves the marked comparison on a neighborhood of those regions. -/
theorem protectedGerm (T : Trace a C) (U : Trace a D) (e h : C.W.X ≃ₜ D.W.X)
    (ec : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (eb : ∀ z, e (T.step.glue.block z) = U.step.glue.block z)
    (F : T.cylinder.X → T.cylinder.X)
    (hs : ∀ y ∈ closure {y | F y ≠ y}, T.step.glue.old y ∉ protectedSet T U e)
    (hc : ∀ p, h (T.step.glue.old (F (T.parametrization p))) = U.step.glue.old (U.parametrization p))
    (hb : ∀ z, h (T.step.glue.block z) = U.step.glue.block z)
    {x} (hx : x ∈ protectedSet T U e) : h =ᶠ[𝓝 x] e := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace L.X := L.closed.1
  have : CompactSpace T.cylinder.X := by
    rw [← isCompact_univ_iff,← Set.range_eq_univ.mpr T.product.2]
    exact isCompact_range T.product.1.1.continuous
  have mx : x ∉ T.step.glue.old '' closure {y | F y ≠ y} := by
    rintro ⟨y,hy,rfl⟩
    exact hs _ hy hx
  filter_upwards [(isClosed_closure.isCompact.image
    T.step.glue.oldEmb.continuous).isClosed.isOpen_compl.mem_nhds mx] with y hy
  rcases traceCover T y with ⟨p,rfl⟩|⟨z,rfl⟩
  · have eq : F (T.parametrization p) = T.parametrization p := by
      by_contra hn
      exact hy ⟨_,subset_closure hn,rfl⟩
    exact (congrArg (h ∘ T.step.glue.old) eq.symm).trans ((hc p).trans (ec p).symm)
  · exact (hb z).trans (eb z).symm

/-- Once a cylinder change realizes smooth wall germs and avoids the
rounding sets, smoothness everywhere follows without any assumption on
the normal jets of the original quotient identification. -/
theorem extendFromWall (T : Trace a C) (U : Trace a D)
    (hk : T.step.endMap.keep = U.step.endMap.keep)
    (hi : T.step.endMap.insert = U.step.endMap.insert)
    (e : C.W.X ≃ₜ D.W.X)
    (ec : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (eb : ∀ z, e (T.step.glue.block z) = U.step.glue.block z)
    (he : ∀ x ∈ protectedSet T U e, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x)
    (F : T.cylinder.X ≃ₜ T.cylinder.X)
    (hf : IsDiffeomorphism T.cylinder.smooth T.cylinder.smooth F)
    (ht : ∀ y, F (T.top.map y) = T.top.map y)
    (hb : ∀ y, F (T.parametrization (y,0)) = T.parametrization (y,0))
    (hs : ∀ y ∈ closure {y | F y ≠ y}, T.step.glue.old y ∉ protectedSet T U e)
    (c : Collar L.smooth T.cylinder T.top.map)
    (G : C.W.X → D.W.X)
    (hw : ∀ w, localMatch C D G (T.step.glue.old (T.top.map (a.a w))))
    (hg : ∀ p, G (T.step.glue.block p) = U.step.glue.block p)
    (r : ℝ) (hr : 0 < r)
    (hj : ∀ p : L.X × Ico (0:ℝ) c.width, p.2.val < r →
      ∀ z, F (T.parametrization z) = c.j p →
        G (T.step.glue.old (c.j p)) = U.step.glue.old (U.parametrization z)) :
    ∃ h : C.W.X ≃ₜ D.W.X,
      (∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) h x) ∧
      (∀ x, h (C.incoming.map x) = D.incoming.map x) ∧
      (∀ y, h (C.outgoing.map y) = D.outgoing.map y) := by
  let V := reparam T F hf ht hb
  obtain ⟨h,l,o,hc,hd⟩ := markedHomeomorph V U hk hi
  refine ⟨h,?_,l,o⟩
  have wallSmooth (w) : matchesAt (charts C.W.smooth) (charts D.W.smooth) h
      (T.step.glue.old (T.top.map (a.a w))) := by
    apply sameGerm (C := C) (D := D) h _ (hw w)
    refine agreeAtWall (D := D) T c r hr ?_ (fun z => (hd z).trans (hg z).symm) w
    intro p hp
    obtain ⟨z,hz⟩ := V.product.2 (c.j p)
    exact (congrArg (h ∘ T.step.glue.old) hz.symm).trans
      ((hc z).trans (hj p hp z hz).symm)
  intro x
  by_cases hx : x ∈ protectedSet T U e
  · exact sameGerm (C := C) (D := D) h (protectedGerm T U e h ec eb F hs hc hd hx)
      (fun n s f y hy _ => he x hx n s f y hy)
  have tx : x ∉ T.step.glue.rounding.zone := fun m => hx (.inl (subset_closure m))
  have ux : h x ∉ U.step.glue.rounding.zone := by
    intro m
    let y := e.symm (h x)
    have my : y ∈ protectedSet T U e := Or.inr (show e y ∈ closure U.step.glue.rounding.zone by
      rw [show e y = h x from e.apply_symm_apply _]
      exact subset_closure m)
    have eq : y = x := h.injective ((protectedGerm T U e h ec eb F hs hc hd my).eq_of_nhds.trans
      (e.apply_symm_apply _))
    exact hx (eq ▸ my)
  rcases traceCover V x with ⟨p,rfl⟩|⟨p,rfl⟩
  · by_cases m : ∃ w, (a.a w,(1:unitInterval)) = p
    · obtain ⟨w,rfl⟩ := m
      change matchesAt (charts C.W.smooth) (charts D.W.smooth) h (V.step.glue.old (V.parametrization (a.a w,1)))
      rw [← V.level]
      exact wallSmooth w
    exact comparisonOnCylinder V U h hc p (not_exists.mp m) tx
      (fun z => ux ((hc p).symm ▸ z))
  · by_cases m : p ∈ range wall
    · obtain ⟨w,rfl⟩ := m
      rw [← (V.step.glue.meet _ _).mpr ⟨w,rfl,rfl⟩]
      exact wallSmooth w
    exact comparisonOnBlock V U h hd p m tx (fun z => ux ((hd p).symm ▸ z))


/-- Local extension problem on the body. The extension is expressed
relative to the quotient identification, so it fixes the entire block. -/
def LocalAdjustment : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {C D : Cobordism L M} (T : Trace a C) (U : Trace a D)
    (e : C.W.X ≃ₜ D.W.X),
    (∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p)) →
    (∀ z, e (T.step.glue.block z) = U.step.glue.block z) →
    ∀ O : Set C.W.X, IsOpen O → protectedSet T U e ⊆ O →
    (∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) →
    ∃ H : OpenPartialHomeomorph C.W.X C.W.X,
      (∀ p, T.step.glue.block p ∈ H.source ∧ H (T.step.glue.block p) = T.step.glue.block p) ∧
      (∀ x, T.step.glue.old (T.top.map x) ∈ H.source ∧
        H (T.step.glue.old (T.top.map x)) = T.step.glue.old (T.top.map x)) ∧
      (∀ y ∈ H.source, localMatch C D (e ∘ H) y) ∧
      ∀ y ∈ H.source, y ∈ protectedSet T U e ∨ H y ∈ protectedSet T U e →
        ⇑H =ᶠ[𝓝 y] id

/-- Relative form of collar comparison. The closed set A may meet
the compact base where the two collar maps already agree. -/
def RelativeCollars : Prop :=
  ∀ {d : ℕ} {L : Closed.{u} d} {W : Body.{u} (d+1)} {i : L.X → W.X}
    (c j : Collar L.smooth W i) (A : Set W.X), IsClosed A →
    (∀ x, i x ∈ A → ∀ᶠ p in 𝓝 (x, (⟨0,le_rfl,c.pos⟩ : Ico (0:ℝ) c.width)),
      ∀ s : Ico (0:ℝ) j.width, s.val = p.2.val → j.j (p.1,s) = c.j p) →
    ∃ (F : W.X ≃ₜ W.X) (r : ℝ), IsDiffeomorphism W.smooth W.smooth F ∧
      (∀ y ∈ closure {y | F y ≠ y}, y ∉ A) ∧ (∀ x, F (i x) = i x) ∧
      0 < r ∧ r ≤ j.width ∧
      ∀ x (s : Ico (0:ℝ) j.width) (t : Ico (0:ℝ) c.width),
        s.val = t.val → s.val < r → F (j.j (x,s)) = c.j (x,t)

theorem wallExtension_of_local (adj : LocalAdjustment.{u}) (rel : RelativeCollars.{u}) :
    wallExtensionType.{u} := by
  intro d k q L M a C D T U hk hi h
  rcases h with rfl|rfl|h
  · exact birth T U hk hi
  · exact cap T U hk hi
  obtain ⟨e,_,_,ec,eb⟩ := markedHomeomorph T U hk hi
  obtain ⟨O,ho,sub,sm⟩ := h e ec eb
  obtain ⟨H,hf,ht,hs,fix⟩ := adj T U e ec eb O ho sub sm
  obtain ⟨c,j,hj⟩ := correctedCollar T U e ec H hf ht hs (by
    intro y hy m
    exact fix y hy (m.imp (fun z => Or.inl (subset_closure z))
      (fun z => Or.inr (subset_closure z))))
  have : CompactSpace L.X := L.closed.1
  have := T.cylinder.smooth.topologicalManifold.hausdorff
  let bot := fun x => T.parametrization (x,0)
  let A := range bot ∪ T.step.glue.old ⁻¹' protectedSet T U e
  have cl : IsClosed A := (isCompact_range (T.product.1.1.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.union
      ((isClosed_closure.union (isClosed_closure.preimage e.continuous)).preimage
        T.step.glue.oldEmb.continuous)
  obtain ⟨F,r,df,supp,top,hr,le,eq⟩ := rel (L := L) c j A cl (by
    intro x hx
    rcases hx with ⟨y,hy⟩|hx
    · rw [T.level] at hy
      exact (zero_ne_one (congrArg Prod.snd (T.product.1.1.injective hy))).elim
    have he := fix _ (ht x).1 (Or.inl hx)
    rw [← c.base x] at he
    filter_upwards [((T.step.glue.oldEmb.continuous.comp
      c.product.1.continuous).continuousAt).eventually he] with p hp
    intro s h
    exact T.step.glue.oldEmb.injective ((hj p.1 s p.2 h).trans hp))
  have bottom (x) : F (bot x) = bot x := by
    by_contra hn
    exact supp _ (subset_closure hn) (.inl (mem_range_self x))
  refine extendFromWall T U hk hi e ec eb (fun x m => sm x (sub m))
    F df top bottom (fun y m z => supp y m (.inr z)) c (e ∘ H)
    (fun w => hs _ (ht _).1) ?_ r hr ?_
  · intro p
    rw [Function.comp_apply,(hf p).2,eb]
  · rintro ⟨x,t⟩ lt z hz
    let s : Ico (0:ℝ) j.width := ⟨t.val,t.property.1,lt_of_lt_of_le lt le⟩
    have he : j.j (x,s) = T.parametrization z :=
      F.injective ((eq x s t rfl lt).trans hz.symm)
    rw [Function.comp_apply,← hj x s t rfl,he,ec]


section RelativeCoordinates
variable {n : ℕ} {W Y : Body.{u} n} {K : Set (Euclidean n)}

private abbrev CoordSmooth (W : Body.{u} n) (g : W.X → Euclidean n) :=
  ∀ y, MapData.ManifoldContDiffToEuclideanAt ⊤ W.smooth.smoothStructure.val g y

/-- Inverse coordinates on two embedded copies of a compact patch.
Blend only where the original comparison is smooth. The two functions
agree on the patch before blending, so the coordinate equations persist. -/
theorem pairedCoordinates (hK : IsCompact K) (i : K → W.X) (j : K → Y.X)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (pi : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z)
    (pj : ∀ z, matchesAt (ambient Subtype.val) (charts Y.smooth) j z)
    (e : W.X ≃ₜ Y.X) (he : ∀ x, e (i x) = j x)
    {A O : Set W.X} (ha : IsCompact A) (ho : IsOpen O) (sub : A ⊆ O)
    (sm : ∀ x ∈ O, matchesAt (charts W.smooth) (charts Y.smooth) e x) :
    ∃ (f : W.X → Euclidean n) (g : Y.X → Euclidean n),
      (∀ x, f (i x) = x.val) ∧ (∀ x, g (j x) = x.val) ∧
      CoordSmooth W f ∧ CoordSmooth Y g ∧ ∀ x ∈ A, f =ᶠ[𝓝 x] g ∘ e := by
  obtain ⟨b,eb,hb⟩ := inverseCoordinates (W := W) hK i hi pi
  obtain ⟨g,eg,hg⟩ := inverseCoordinates (W := Y) hK j hj pj
  obtain ⟨η,hη,_,supp,V,hv,mv,one⟩ := Differential.fixedCutoff W.smooth A O ha ho sub
  let χ := fun x => (η x).val
  let f := fun x => b x + χ x • (g (e x) - b x)
  refine ⟨f,g,fun x => by simp [f,he,eg,eb],eg,?_,hg,?_⟩
  · intro y
    obtain ⟨c,hc,hy⟩ := W.smooth.smoothStructure.property.1.1 y
    apply SubmanifoldExtension.euclidean_smooth_of_chart W.smooth.smoothStructure.property.1 hc hy
    obtain ⟨B,ob,mb,F,hF,ef⟩ := (hb y).2 c hc hy
    by_cases m : y ∈ O
    · have plot := CollarComparison.chart_symm_identity_plot (R := W.smooth) hc (c.map_source hy)
      have p := (sm _ (show c.symm (c y) ∈ O by rwa [c.left_inv hy]) n
        _ c.symm (c y) rfl).mp plot
      obtain ⟨d,hd,md⟩ := Y.smooth.smoothStructure.property.1.1 (e (c.symm (c y)))
      have pg : ambient g (ModelData.modelSet n W.kind) (e ∘ c.symm) (c y) :=
        LocalCoordinateExtension.comp
          (LocalCoordinateExtension.precomp ((hg _).2 d hd md) p.1 rfl)
          (show MapData.LocalCoordinateExtension ⊤ Subtype.val
            (fun z => (d (e (c.symm z))).val) (c y) from p.2 d hd md)
      obtain ⟨G,og,mg,H,hH,eh⟩ := pg
      obtain ⟨P,op,mp,C,hC,ec⟩ := (hη y).2 c hc hy
      let S := (B ∩ G) ∩ P
      have h₁ : ContDiffOn ℝ ∞ F S := hF.mono (fun _ h => h.1.1)
      have h₂ : ContDiffOn ℝ ∞ H S := hH.mono (fun _ h => h.1.2)
      have h₃ : ContDiffOn ℝ ∞ (fun z => C z 0) S :=
        (contDiff_apply ℝ _ 0).comp_contDiffOn (hC.mono inter_subset_right)
      refine ⟨S,(ob.inter og).inter op,⟨⟨mb,mg⟩,mp⟩,
        fun z => F z + C z 0 • (H z - F z),h₁.add (h₃.smul (h₂.sub h₁)),?_⟩
      filter_upwards [ef,ec,(c.continuousAt hy).eventually eh,c.open_source.mem_nhds hy]
        with z ez cz hz mz
      have zH : H (c z).val = g (e z) := hz.trans (congrArg (g ∘ e) (c.left_inv mz))
      change F (c z).val + C (c z).val 0 • (H (c z).val - F (c z).val) = f z
      rw [ez,zH,congrFun cz 0]
    · refine ⟨B,ob,mb,F,hF,?_⟩
      have hn : y ∉ tsupport χ := fun h => m (supp h)
      filter_upwards [ef,(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with z ez hz
      have hz' : χ z = 0 := by
        by_contra h
        exact hz (subset_closure h)
      exact ez.trans (by simp [f,hz'])
  · intro x hx
    filter_upwards [hv.mem_nhds (mv hx)] with z hz
    have h : χ z = 1 := one _ hz
    simp [f,h]

end RelativeCoordinates

theorem pairedChart {K : Set (Euclidean (d+1))} (hK : IsCompact K)
    (hd : UniqueDiffOn ℝ K) (ne : K.Nonempty)
    (i : K → C.W.X) (j : K → D.W.X)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (pi : ∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) i z)
    (pj : ∀ z, matchesAt (ambient Subtype.val) (charts D.W.smooth) j z)
    (bi : ∀ x, i x ∉ boundary C.W.smooth) (bj : ∀ x, j x ∉ boundary D.W.smooth)
    (e : C.W.X ≃ₜ D.W.X) (he : ∀ x, e (i x) = j x)
    {A O : Set C.W.X} (ha : IsCompact A) (ho : IsOpen O) (sub : A ⊆ O)
    (sm : ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) :
    ∃ G : OpenPartialHomeomorph C.W.X D.W.X,
      (∀ x, i x ∈ G.source ∧ G (i x) = j x) ∧
      (∀ x, i x ∈ A → ⇑G =ᶠ[𝓝 (i x)] e) ∧
      ∀ y ∈ G.source, localMatch C D G y := by
  obtain ⟨f,g,ef,eg,hf,hg,agree⟩ := pairedCoordinates (W := C.W) (Y := D.W)
    hK i j hi hj pi pj e he ha ho sub sm
  obtain ⟨B,ob,mb,l,hl,el,fl⟩ := extendInteriorWith (W := C.W) hK hd i hi pi bi f ef hf
  obtain ⟨R,or',mr,r,hr,er,gr⟩ := extendInteriorWith (W := D.W) hK hd j hj pj bj g eg hg
  let P := B ∩ R
  let I := l ∘ Set.inclusion (show P ⊆ B from inter_subset_left)
  let J := r ∘ Set.inclusion (show P ⊆ R from inter_subset_right)
  have hI := restrictChart (C := C) ob (ob.inter or') inter_subset_left hl
  have hJ := restrictChart (C := D) or' (ob.inter or') inter_subset_right hr
  let : Nonempty P := (ne.mono (subset_inter mb mr)).to_subtype
  let E := hI.1.toOpenPartialHomeomorph I
  let F := hJ.1.toOpenPartialHomeomorph J
  let G := E.symm.trans F
  have center (x : P) : I x ∈ G.source ∧ G (I x) = J x := by
    have m : x ∈ E.source := mem_univ _
    exact ⟨⟨E.map_source m,mem_univ _⟩,congrArg F (E.left_inv m)⟩
  have mI (x : K) : i x ∈ range I :=
    ⟨⟨x.val,mb x.property,mr x.property⟩,el x⟩
  refine ⟨G,?_,?_,?_⟩
  · intro x
    have h := center ⟨x.val,mb x.property,mr x.property⟩
    change l ⟨x.val,mb x.property⟩ ∈ G.source ∧
      G (l ⟨x.val,mb x.property⟩) = r ⟨x.val,mr x.property⟩ at h
    rwa [el,er] at h
  · intro x hx
    have mJ : e (i x) ∈ range J :=
      ⟨⟨x.val,mb x.property,mr x.property⟩,(er x).trans (he x).symm⟩
    filter_upwards [hI.1.isOpen_range.mem_nhds (mI x),
      e.continuous.continuousAt (hJ.1.isOpen_range.mem_nhds mJ),agree _ hx] with y my ny hy
    obtain ⟨u,rfl⟩ := my
    obtain ⟨v,hv⟩ := ny
    have uv : u = v := Subtype.ext ((fl _).symm.trans
      (hy.trans ((congrArg g hv.symm).trans (gr _))))
    exact (center u).2.trans ((congrArg J uv).trans hv)
  · intro y hy
    have m : y ∈ range I := ⟨E.symm y,E.right_inv hy.1⟩
    obtain ⟨x,rfl⟩ := m
    exact localComparisonAt (C := C) (D := D) (i := I) (j := J) G
      (fun z => (center z).2) x (hI.2 x) (hJ.2 x)
      (hI.1.isOpen_range.mem_nhds (mem_range_self x)) hI.1.injective


/-- Relative version of blockLocalComparison. On the compact part
already covered by the smooth comparison the full germs coincide. -/
theorem relativeBlock (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (eb : ∀ z, e (T.step.glue.block z) = U.step.glue.block z)
    {Z O : Set C.W.X} (ha : IsCompact Z) (ho : IsOpen O) (sub : Z ⊆ O)
    (sm : ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x)
    (S : Set (Handle k q)) (hs : IsCompact S) (ne : S.Nonempty)
    (hf : ∀ p ∈ S, ‖p.2.val‖ < 1)
    (hz : ∀ p ∈ S, T.step.glue.block p ∉ protectedSet T U e) :
    ∃ G : OpenPartialHomeomorph C.W.X D.W.X,
      (∀ z ∈ S, ∀ᶠ p in 𝓝 z, T.step.glue.block p ∈ G.source ∧
        G (T.step.glue.block p) = U.step.glue.block p) ∧
      (∀ z ∈ S, T.step.glue.block z ∈ Z → ⇑G =ᶠ[𝓝 (T.step.glue.block z)] e) ∧
      ∀ y ∈ G.source, localMatch C D G y := by
  let A : (V k × V q) ≃L[ℝ] Euclidean (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [V,Euclidean,ModelData.Euclidean,Module.finrank_prod,a.dim])
  let f := boxCoord A
  obtain ⟨ef,cv,ip⟩ := boxGeometry A
  have cp := isCompact_range ef.continuous
  let good := {p : Handle k q | ‖p.2.val‖ < 1} ∩
    T.step.glue.block ⁻¹' (protectedSet T U e)ᶜ
  have og : IsOpen good := (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm
    continuous_const).inter ((isClosed_closure.union
      (isClosed_closure.preimage e.continuous)).isOpen_compl.preimage T.step.glue.blockEmb.continuous)
  obtain ⟨V,ov,ev⟩ := ef.isInducing.isOpen_iff.mp og
  obtain ⟨K,B,hk,hd,ob,sb,pb,ku⟩ := compactPatch cp cv ip (hs.image ef.continuous)
    (image_subset_range _ _) ov (by
      rintro _ ⟨p,hp,rfl⟩
      change p ∈ f ⁻¹' V
      rw [ev]
      exact ⟨hf p hp,hz p hp⟩)
  choose l hl using fun x : K => (ku x.property).1
  have el : f ∘ l = Subtype.val := funext hl
  have il : IsEmbedding l := ef.of_comp_iff.mp (el.symm ▸ IsEmbedding.subtypeVal)
  have gl (x : K) : l x ∈ good := by
    rw [← ev,mem_preimage,hl]
    exact (ku x.property).2
  have m (p) (h : f p ∈ B) : ∃ x : K, l x = p :=
    ⟨⟨_,pb ⟨mem_range_self p,h⟩⟩,ef.injective (hl _)⟩
  obtain ⟨w,hw⟩ := ne
  have kn : K.Nonempty := ⟨_,pb ⟨mem_range_self w,sb (mem_image_of_mem _ hw)⟩⟩
  obtain ⟨G,hg,he,hm⟩ := pairedChart (C := C) (D := D) hk hd kn _ _
    (T.step.glue.blockEmb.comp il) (U.step.glue.blockEmb.comp il)
    (boxPlots T A l hl (fun x h => (gl x).2 (.inl h)))
    (boxPlots U A l hl (fun x h => (gl x).2 (.inr (by rw [mem_preimage,eb]; exact h))))
    (fun x => blockInterior T _ (gl x).1) (fun x => blockInterior U _ (gl x).1)
    e (fun x => eb _) ha ho sub sm
  refine ⟨G,?_,?_,hm⟩
  · intro z hz'
    filter_upwards [ef.continuous.continuousAt (x := z)
      (ob.mem_nhds (sb (mem_image_of_mem _ hz')))] with p hp
    obtain ⟨x,rfl⟩ := m p hp
    exact hg x
  · intro z hz'
    obtain ⟨x,rfl⟩ := m z (sb (mem_image_of_mem _ hz'))
    exact he x


private theorem patchNear {X : Type u} [TopologicalSpace X] [T2Space X]
    {B W : Set X} (hb : IsCompact B) (f : X → X) (fix : EqOn f id B)
    (openW : IsOpen W) (bw : B ⊆ W)
    (loc : ∀ x ∈ W, ∃ E : OpenPartialHomeomorph X X, x ∈ E.source ∧ f =ᶠ[𝓝 x] E) :
    ∃ H : OpenPartialHomeomorph X X, B ⊆ H.source ∧ H.source ⊆ W ∧ ⇑H = f := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨OpenPartialHomeomorph.ofSet W openW,bw,Subset.rfl,funext fun x => isEmptyElim x⟩
  | inr h =>
    have nh (x) (hx : x ∈ W) : map f (𝓝 x) = 𝓝 (f x) := by
      obtain ⟨E,m,eq⟩ := loc x hx
      rw [map_congr eq,E.map_nhds_eq m,eq.eq_of_nhds]
    have inj : InjOn f B := fun x hx y hy eq =>
      (fix hx).symm.trans (eq.trans (fix hy))
    obtain ⟨U,ou,bu,iu⟩ := inj.exists_isOpen_superset hb
      (fun x hx => (nh x (bw hx)).le) (by
        intro x hx
        obtain ⟨E,m,eq⟩ := loc x (bw hx)
        exact ⟨_,inter_mem (E.open_source.mem_nhds m) eq,fun y hy z hz h =>
          E.injOn hy.1 hz.1 (hy.2.symm.trans (h.trans hz.2))⟩)
    have op := ou.inter openW
    have co : ContinuousOn f (U ∩ W) := fun x hx =>
      (show ContinuousAt f x from (nh x hx.2).le).continuousWithinAt
    have om : IsOpenMap ((U ∩ W).domRestrict f) := by
      apply isOpenMap_iff_nhds_le.mpr
      intro x
      change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
      rw [← map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq,nh _ x.property.2]
    exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((iu.mono inter_subset_left).toPartialEquiv f (U ∩ W)) co om op,
      subset_inter bu bw,inter_subset_right,rfl⟩

private theorem smoothRegion (T : Trace a C) (U : Trace a D) (e : C.W.X ≃ₜ D.W.X)
    (ec : ∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p))
    (eb : ∀ z, e (T.step.glue.block z) = U.step.glue.block z)
    {O : Set C.W.X} (ho : IsOpen O) (sub : protectedSet T U e ⊆ O)
    (sm : ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) :
    ∃ V : Set C.W.X, IsOpen V ∧ protectedSet T U e ∪ range C.outgoing.map ⊆ V ∧
      ∀ x ∈ closure V, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have := C.compact
  have : CompactSpace M.X := M.closed.1
  let K := T.step.glue.block '' {p | ‖p.1.val‖ = 1}
  have ck : IsClosed K := ((isClosed_eq (continuous_subtype_val.comp continuous_fst).norm
    continuous_const).isCompact.image T.step.glue.blockEmb.continuous).isClosed
  have co : Continuous C.outgoing.map :=
    continuous_iff_continuousAt.mpr fun x => (DGlue.faceSmooth C.outgoing x).1
  have incl : protectedSet T U e ∪ range C.outgoing.map ⊆ O ∪ Kᶜ := by
    rintro x (hx|⟨y,rfl⟩)
    · exact Or.inl (sub hx)
    apply or_iff_not_imp_left.mpr
    rintro h ⟨p,hp,hx⟩
    have eq : ‖p.2.val‖ = 1 := le_antisymm p.2.property (le_of_not_gt fun lt =>
      blockInterior T p lt (hx.symm ▸ (C.outgoing.incl y).property))
    apply h
    rw [← hx]
    exact sub (.inl (subset_closure (rimInZone T (⟨_,hp⟩,⟨_,eq⟩))))
  obtain ⟨V,ov,mv,sv⟩ := normal_exists_closure_subset
    ((isClosed_closure.union (isClosed_closure.preimage e.continuous)).union
      (isCompact_range co).isClosed) (ho.union ck.isOpen_compl) incl
  refine ⟨V,ov,mv,?_⟩
  intro x hx
  by_cases m : x ∈ O
  · exact sm x m
  have nk := (sv hx).resolve_left m
  have nt : x ∉ T.step.glue.rounding.zone := fun h => m (sub (.inl (subset_closure h)))
  have nu : e x ∉ U.step.glue.rounding.zone := fun h => m (sub (.inr (subset_closure h)))
  rcases traceCover T x with ⟨p,rfl⟩|⟨p,rfl⟩
  · refine comparisonOnCylinder T U e ec p ?_ nt (fun h => nu ((ec p).symm ▸ h))
    intro w hw
    exact nk ⟨wall w,w.1.property,((markMeet T p _).mpr ⟨w,hw,rfl⟩).symm⟩
  · refine comparisonOnBlock T U e eb p ?_ nt (fun h => nu ((eb p).symm ▸ h))
    rintro ⟨w,rfl⟩
    exact nk ⟨wall w,w.1.property,rfl⟩


theorem localAdjustment : LocalAdjustment.{u} := by
  classical
  intro d k q L M a C D T U e ec eb O ho sub sm
  have := C.W.smooth.topologicalManifold.hausdorff
  have := C.compact
  have : CompactSpace M.X := M.closed.1
  obtain ⟨R,ro,sr,mr⟩ := smoothRegion T U e ec eb ho sub sm
  obtain ⟨V,vo,sv,mv⟩ := normal_exists_closure_subset
    (show IsClosed (protectedSet T U e ∪ range C.outgoing.map) from
      (isClosed_closure.union (isClosed_closure.preimage e.continuous)).union
      (isCompact_range (show Continuous C.outgoing.map from
        continuous_iff_continuousAt.mpr fun x => (DGlue.faceSmooth C.outgoing x).1)).isClosed)
    ro sr
  let S := T.step.glue.block ⁻¹' Vᶜ
  have cs : IsCompact S := (vo.isClosed_compl.preimage T.step.glue.blockEmb.continuous).isCompact
  have hf (p) (hp : p ∈ S) : ‖p.2.val‖ < 1 := by
    refine lt_of_le_of_ne p.2.property fun h => hp (sv (.inr ?_))
    exact ⟨_,T.step.newEnd (⟨p.2.val,h⟩,p.1)⟩
  have hz (p) (hp : p ∈ S) : T.step.glue.block p ∉ protectedSet T U e :=
    fun h => hp (sv (.inl h))
  have aux : ∃ G : OpenPartialHomeomorph C.W.X D.W.X,
      ∀ p ∈ S, T.step.glue.block p ∈ G.source ∧
        G (T.step.glue.block p) = U.step.glue.block p ∧
        (T.step.glue.block p ∈ closure V → ⇑G =ᶠ[𝓝 (T.step.glue.block p)] e) ∧
        (∀ y ∈ G.source, localMatch C D G y) := by
    by_cases ne : S.Nonempty
    · obtain ⟨G,hg,he,hm⟩ := relativeBlock T U e eb isClosed_closure.isCompact ro mv
        (fun x h => mr x (subset_closure h)) S cs ne hf hz
      exact ⟨G,fun p hp => ⟨(hg p hp).self_of_nhds.1,(hg p hp).self_of_nhds.2,he p hp,hm⟩⟩
    exact ⟨e.toOpenPartialHomeomorph,fun p hp => (ne ⟨p,hp⟩).elim⟩
  obtain ⟨G,hg⟩ := aux
  let J := G.transHomeomorph e.symm
  let f := V.piecewise id J
  let B := range T.step.glue.block ∪ (protectedSet T U e ∪ range C.outgoing.map)
  have co : Continuous C.outgoing.map :=
    continuous_iff_continuousAt.mpr fun x => (DGlue.faceSmooth C.outgoing x).1
  have cb : IsCompact B := (isCompact_range T.step.glue.blockEmb.continuous).union
    (((isClosed_closure.union (isClosed_closure.preimage e.continuous))).isCompact.union
      (isCompact_range co))
  have ef (x) (hx : x ∈ V) : f =ᶠ[𝓝 x] id :=
    (vo.eventually_mem hx).mono fun _ h => Set.piecewise_eq_of_mem _ _ _ h
  have get (x) (hx : x ∈ B) (h : x ∉ V) : ∃ p ∈ S, T.step.glue.block p = x := by
    obtain ⟨p,rfl⟩ := hx.resolve_right (fun m => h (sv m))
    exact ⟨p,h,rfl⟩
  have fix : EqOn f id B := by
    intro x hx
    by_cases m : x ∈ V
    · exact (ef x m).eq_of_nhds
    obtain ⟨p,hp,rfl⟩ := get x hx m
    rw [show f _ = J (T.step.glue.block p) from Set.piecewise_eq_of_notMem _ _ _ m]
    exact (congrArg e.symm ((hg p hp).2.1.trans (eb p).symm)).trans (e.symm_apply_apply _)
  let W := {x | (x ∈ R ∧ f =ᶠ[𝓝 x] id) ∨
    (x ∈ J.source ∧ f =ᶠ[𝓝 x] J ∧ ∀ y ∈ G.source, localMatch C D G y)}
  have bw : B ⊆ interior W := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    by_cases m : x ∈ V
    · filter_upwards [vo.mem_nhds m] with y hy
      exact Or.inl ⟨mv (subset_closure hy),ef y hy⟩
    obtain ⟨p,hp,rfl⟩ := get x hx m
    obtain ⟨mj,_,he,hm⟩ := hg p hp
    have eq : f =ᶠ[𝓝 (T.step.glue.block p)] J := by
      by_cases h : T.step.glue.block p ∈ closure V
      · filter_upwards [he h] with y hy
        by_cases a' : y ∈ V
        · exact (Set.piecewise_eq_of_mem V id J a').trans
            ((e.symm_apply_apply y).symm.trans (congrArg e.symm hy.symm))
        exact Set.piecewise_eq_of_notMem _ _ _ a'
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      exact Set.piecewise_eq_of_notMem _ _ _ (fun m' => hy (subset_closure m'))
    filter_upwards [G.open_source.mem_nhds mj,eventually_eventually_nhds.mpr eq] with y hy ey
    exact Or.inr ⟨hy,ey,hm⟩
  obtain ⟨H,bh,hw,eh⟩ := patchNear cb f fix isOpen_interior bw (by
    intro x hx
    rcases (show x ∈ W from interior_subset hx) with ⟨_,h⟩|⟨m,h,_⟩
    · exact ⟨OpenPartialHomeomorph.ofSet univ isOpen_univ,mem_univ _,h⟩
    · exact ⟨J,m,h⟩)
  have center (x) (hx : x ∈ B) : x ∈ H.source ∧ H x = x :=
    ⟨bh hx,(congrFun eh _).trans (fix hx)⟩
  refine ⟨H,fun p => center _ (.inl (mem_range_self p)),?_,?_,?_⟩
  · intro x
    apply center
    by_cases h : x ∈ complement a
    · exact Or.inr (.inr ⟨_,T.step.oldEnd ⟨x,h⟩⟩)
    obtain ⟨w,_,rfl⟩ := not_not.mp h
    exact Or.inl ⟨wall w,((T.step.glue.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩
  · intro x hx
    rw [eh]
    rcases (show x ∈ W from interior_subset (hw hx)) with ⟨m,h⟩|⟨m,h,hm⟩
    · have lm : localMatch C D e x := fun n s f t ht _ => mr x (subset_closure m) n s f t ht
      exact lm.congr (h.symm.fun_comp e)
    apply (hm x m).congr
    filter_upwards [h] with z hz
    exact (e.apply_symm_apply (G z)).symm.trans (congrArg e hz.symm)
  · intro x hx m
    have mx : x ∈ protectedSet T U e := by
      rcases m with h|h
      · exact h
      have c := center _ (Or.inr (Or.inl h))
      exact H.injOn c.1 hx c.2 ▸ h
    rw [eh]
    exact ef x (sv (.inl mx))


namespace Synchronized
open CollarComparison
variable {m : ℕ} {M : Body.{u} m} {P : Type u} [TopologicalSpace P]
    {K : Set P} {Z : Set M.X} {H J H' J' H'' J'' : P → M.X}

def Moves (M : Body.{u} m) (K : Set P) (Z : Set M.X) (H J H' J' : P → M.X) :=
  ∃ f g : M.X → M.X,
    IsDiffeomorphism M.smooth M.smooth f ∧ IsDiffeomorphism M.smooth M.smooth g ∧
    (∀ x, f x ∈ Z ↔ x ∈ Z) ∧ EqOn f g Z ∧
    (∀ p ∈ K, f ∘ H =ᶠ[𝓝 p] H') ∧ ∀ p ∈ K, g ∘ J =ᶠ[𝓝 p] J'

theorem Moves.symm (h : Moves M K Z H J H' J') : Moves M K Z H' J' H J := by
  obtain ⟨f,g,⟨df,i,di,li,ri⟩,⟨dg,j,dj,lj,rj⟩,z,eq,ef,eg⟩ := h
  have iz (x) : i x ∈ Z ↔ x ∈ Z := by rw [← z (i x),ri]
  refine ⟨i,j,⟨di,f,df,ri,li⟩,⟨dj,g,dg,rj,lj⟩,iz,?_,?_,?_⟩
  · intro x hx
    exact lj.injective (((eq ((iz x).mpr hx)).symm.trans (ri x)).trans (rj x).symm)
  · intro p hp
    exact (ef p hp).mono fun y hy => (congrArg i hy).symm.trans (li _)
  · intro p hp
    exact (eg p hp).mono fun y hy => (congrArg j hy).symm.trans (lj _)

theorem diffComp {f g : M.X → M.X} (a : IsDiffeomorphism M.smooth M.smooth f)
    (b : IsDiffeomorphism M.smooth M.smooth g) :
    IsDiffeomorphism M.smooth M.smooth (g ∘ f) := by
  obtain ⟨df,i,di,li,ri⟩ := a
  obtain ⟨dg,j,dj,lj,rj⟩ := b
  exact ⟨manifoldContDiff_comp _ _ _ _ M.smooth.smoothStructure.property.1.1 f g df dg,
    i ∘ j,manifoldContDiff_comp _ _ _ _ M.smooth.smoothStructure.property.1.1 j i dj di,
    lj.comp li, rj.comp ri⟩

theorem Moves.trans (h : Moves M K Z H J H' J') (k : Moves M K Z H' J' H'' J'') :
    Moves M K Z H J H'' J'' := by
  obtain ⟨f,g,df,dg,z,eq,ef,eg⟩ := h
  obtain ⟨f',g',df',dg',z',eq',ef',eg'⟩ := k
  exact ⟨f' ∘ f,g' ∘ g,diffComp (M := M) df df',diffComp (M := M) dg dg',
    fun x => (z' _).trans (z x),fun x hx =>
      (eq' ((z x).mpr hx)).trans (congrArg g' (eq hx)),
    fun p hp => ((ef p hp).fun_comp f').trans (ef' p hp),
    fun p hp => ((eg p hp).fun_comp g').trans (eg' p hp)⟩

theorem propagate (H J : ℝ → P → M.X)
    (step : ∀ a : unitInterval, ∀ᶠ t in 𝓝 a, Moves M K Z (H a) (J a) (H t.val) (J t.val)) :
    Moves M K Z (H 0) (J 0) (H 1) (J 1) := by
  let S := {a : unitInterval | Moves M K Z (H 0) (J 0) (H a) (J a)}
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (step a).mono fun t ht h => ha (Moves.trans h ht.symm)
    · exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (step a).mono fun t ht => Moves.trans ha ht
  have m0 : (0 : unitInterval) ∈ S := (step 0).self_of_nhds
  exact show (1 : unitInterval) ∈ S from cl.eq_univ ⟨_,m0⟩ ▸ mem_univ _

/-- A time step in a prescribed common domain, with the cutoff chosen
after both paths have been restricted. -/
theorem timeChange (H : ℝ → P → M.X) (a : ℝ) {V : Set P}
    (vo : IsOpen V) (inj : InjOn (H a) V) (reg : ∀ p ∈ V, RegularAt M H a p)
    (χ : M.X → ℝ) (smooth : PartitionData.ScalarSmooth M.smooth.smoothStructure.val χ)
    (compact : IsCompact (tsupport χ)) (sub : tsupport χ ⊆ H a '' V) :
    ∃ f : ℝ → M.X → M.X,
      (∀ᶠ t in 𝓝 a, IsDiffeomorphism M.smooth M.smooth (f t)) ∧
      (∀ t x, x ∉ tsupport χ → f t x = x) ∧
      ∀ p ∈ V, ∀ t, f t (H a p) = H (a + χ (H a p) * (t-a)) p := by
  classical
  let f := fun (t : ℝ) (x : M.X) =>
    if h : x ∈ H a '' V then H (a + χ x * (t-a)) h.choose else x
  have law (p) (hp : p ∈ V) (t) :
      f t (H a p) = H (a + χ (H a p) * (t-a)) p := by
    have h : H a p ∈ H a '' V := ⟨p,hp,rfl⟩
    dsimp only [f]
    rw [dite_eq_left h,inj h.choose_spec.1 hp h.choose_spec.2]
  have fixed (t x) (h : χ x * (t-a) = 0) : f t x = x := by
    by_cases m : x ∈ H a '' V
    · obtain ⟨p,hp,rfl⟩ := m
      rw [law p hp,h,add_zero]
    exact dite_eq_right m
  have out (t x) (h : x ∉ tsupport χ) : f t x = x :=
    fixed t x (mul_eq_zero.mpr (Or.inl (by
      by_contra hn
      exact h (subset_closure hn))))
  refine ⟨f,smallStep (W := M) compact (fun x => fixed a x (by simp)) out ?_,out,law⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := sub hx
  exact (reg p hp).2.2 χ smooth f ((vo.eventually_mem hp).mono law)


theorem commonStep (H J : ℝ → P → M.X) (a : unitInterval)
    {W U : Set M.X} (uo : IsOpen U) (hk : IsCompact K)
    (sub : H a '' K ⊆ U) (base : EqOn (H a) (J a) K) (inj : InjOn (H a) K)
    (rh : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, RegularAt M H a q)
    (rj : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, RegularAt M J a q)
    (both : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ t : unitInterval,
      (H t q ∈ W ↔ H a q ∈ W) ∧ (H a q ∈ W → H t q = J t q)) :
    ∀ᶠ t in 𝓝 a, Moves M K (W ∪ Uᶜ) (H a) (J a) (H t.val) (J t.val) := by
  have := M.smooth.topologicalManifold.hausdorff
  have jinj : InjOn (J a) K := fun x hx y hy eq =>
    inj hx hy ((base hx).trans (eq.trans (base hy).symm))
  have ch : ∀ p ∈ K, ContinuousAt (H a) p := fun p hp => (rh p hp).self_of_nhds.1.le
  have cj : ∀ p ∈ K, ContinuousAt (J a) p := fun p hp => (rj p hp).self_of_nhds.1.le
  obtain ⟨B,ob,kb,ib⟩ := inj.exists_isOpen_superset hk ch
    (fun p hp => (rh p hp).self_of_nhds.2.1)
  obtain ⟨D,od,kd,id'⟩ := jinj.exists_isOpen_superset hk cj
    (fun p hp => (rj p hp).self_of_nhds.2.1)
  let R := {q | RegularAt M H a q ∧ RegularAt M J a q ∧ ∀ t : unitInterval,
    (H t q ∈ W ↔ H a q ∈ W) ∧ (H a q ∈ W → H t q = J t q)}
  let V := (B ∩ D) ∩ interior R
  have vo : IsOpen V := (ob.inter od).inter isOpen_interior
  have kv : K ⊆ V := fun p hp => ⟨⟨kb hp,kd hp⟩,mem_interior_iff_mem_nhds.mpr
    ((rh p hp).and ((rj p hp).and (both p hp)))⟩
  have vr (p) (hp : p ∈ V) : p ∈ R := interior_subset hp.2
  have op (F : ℝ → P → M.X) (r : ∀ p ∈ V, RegularAt M F a p) : IsOpen (F a '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [← (r p hp).1]
    exact image_mem_map (vo.mem_nhds hp)
  have h₁ := fun p hp => (vr p hp).1
  have h₂ := fun p hp => (vr p hp).2.1
  have sk : H a '' K ⊆ J a '' V := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,kv hp,(base hp).symm⟩
  obtain ⟨η,hs,cp,m,E,oe,ke,one⟩ := Differential.fixedCutoff M.smooth (H a '' K)
    (U ∩ (H a '' V ∩ J a '' V))
    (hk.image_of_continuousOn fun p hp => (ch p hp).continuousWithinAt)
    (uo.inter ((op H h₁).inter (op J h₂))) (subset_inter sub (subset_inter (image_mono kv) sk))
  let χ := fun x => (η x).val
  obtain ⟨f,df,of',ef⟩ := timeChange (M := M) H a vo (ib.mono fun _ h => h.1.1)
    h₁ χ hs cp (fun _ h => (m h).2.1)
  obtain ⟨g,dg,og,eg⟩ := timeChange (M := M) J a vo (id'.mono fun _ h => h.1.2)
    h₂ χ hs cp (fun _ h => (m h).2.2)
  filter_upwards [continuous_subtype_val.continuousAt.eventually (df.and dg)] with t ht
  have keep (x) : (f t x ∈ W ↔ x ∈ W) ∧ (x ∈ W → f t x = g t x) := by
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨p,hp,rfl⟩ := (m hx).2.1
      let r := χ (H a p)
      have hr : r ∈ Icc (0:ℝ) 1 := (η _).property
      let s : unitInterval := ⟨a.val + r * (t.val-a.val),by
        constructor
        · nlinarith [mul_nonneg hr.1 t.property.1,mul_nonneg (sub_nonneg.mpr hr.2) a.property.1]
        · nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr t.property.2),
            mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr a.property.2)]⟩
      have pair := (vr p hp).2.2
      rw [ef p hp]
      refine ⟨(pair s).1,fun w => ((pair s).2 w).trans ?_⟩
      have eq := (pair a).2 w
      simp only [s,r,eq,eg p hp]
    rw [of' _ _ hx,og _ _ hx]
    exact ⟨Iff.rfl,fun _ => rfl⟩
  have out (x) (hx : x ∉ U) : f t x = x ∧ g t x = x :=
    ⟨of' _ _ (fun h => hx (m h).1),og _ _ (fun h => hx (m h).1)⟩
  have fi : Function.Injective (f t) := ht.1.2.choose_spec.2.1.injective
  refine ⟨f t,g t,ht.1,ht.2,?_,?_,?_,?_⟩
  · intro x
    exact or_congr (keep x).1 ⟨fun h => (fi (out _ h).1) ▸ h,
      fun h => show f t x ∉ U by rw [(out x h).1]; exact h⟩
  · rintro x (h|h)
    · exact (keep x).2 h
    exact (out x h).1.trans (out x h).2.symm
  · intro p hp
    filter_upwards [vo.mem_nhds (kv hp),ch p hp (oe.mem_nhds (ke ⟨p,hp,rfl⟩))] with q hq he
    have eq : χ (H a q) = 1 := one _ he
    simp [ef q hq,eq]
  · intro p hp
    filter_upwards [vo.mem_nhds (kv hp),cj p hp (oe.mem_nhds (ke ⟨p,hp,base hp⟩))] with q hq he
    have eq : χ (J a q) = 1 := one _ he
    simp [eg q hq,eq]


section Base
variable {n : ℕ} {L : Closed.{u} n} {N : Body.{u} (n+1)}
  {i : L.X → N.X} (c j : Collar L.smooth N i)

def band (V : Set L.X) := c.j '' (V ×ˢ univ)

theorem heightBand (V : Set L.X) (x : L.X) (s : ℝ) :
    atHeight c x s ∈ band c V ↔ x ∈ V := by
  have h (t : Ico (0:ℝ) c.width) : c.j (x,t) ∈ band c V ↔ x ∈ V := by
    constructor
    · rintro ⟨p,hp,e⟩
      obtain rfl := c.product.1.injective e
      exact hp.1
    exact fun m => ⟨_,⟨m,mem_univ _⟩,rfl⟩
  unfold atHeight
  split
  · exact h _
  · rw [← c.base]
    exact h _

theorem alignedPaths {V : Set L.X} {B : Set (Ico (0:ℝ) c.width)}
    (ob : IsOpen B) (mb : ⟨0,le_rfl,c.pos⟩ ∈ B)
    (short : ∀ t ∈ B, t.val < j.width)
    (eq : ∀ x ∈ V, ∀ t ∈ B, ∀ s : Ico (0:ℝ) j.width, s.val = t.val → j.j (x,s) = c.j (x,t))
    (x : L.X) (a : unitInterval) :
    ∀ᶠ q in 𝓝 (x,foot), ∀ t : unitInterval,
      (path j c t q ∈ band c V ↔ path j c a q ∈ band c V) ∧
      (path j c a q ∈ band c V → path j c t q = path c c t q) := by
  let zero : Ico (0:ℝ) j.width := ⟨0,le_rfl,j.pos⟩
  have im : j.j (x,zero) ∈ c.j '' (univ ×ˢ B) :=
    ⟨_,⟨mem_univ x,mb⟩,(c.base x).trans (j.base x).symm⟩
  obtain ⟨A,ha,D,hd,inc⟩ := mem_nhds_prod_iff.mp
    (j.product.1.continuous.continuousAt
      ((c.product.1.isOpenMap _ (isOpen_univ.prod ob)).mem_nhds im))
  obtain ⟨r,hr,sr⟩ := Metric.mem_nhds_iff.mp hd
  obtain ⟨b,hb,sb⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds mb)
  let δ := min (min r b) (min c.width j.width)
  have pos : 0 < δ := lt_min (lt_min hr hb) (lt_min c.pos j.pos)
  have ht : ∀ᶠ s : Height in 𝓝 foot, s.val < δ :=
    continuous_subtype_val.continuousAt (gt_mem_nhds (show foot.val < δ from pos))
  filter_upwards [prod_mem_nhds ha ht] with q hq
  have control (s : ℝ) (hs : 0 ≤ s) (le : s ≤ q.2.val) :
      ((coords j c q.1 s).1 ∈ V ↔ q.1 ∈ V) ∧ (q.1 ∈ V →
        coords j c q.1 s = coords c c q.1 s ∧ (coords j c q.1 s).1 = q.1) := by
    have lt : s < δ := le.trans_lt hq.2
    simp only [δ,lt_min_iff] at lt
    let u : Ico (0:ℝ) j.width := ⟨s,hs,lt.2.2⟩
    let v : Ico (0:ℝ) c.width := ⟨s,hs,lt.2.1⟩
    have du : u ∈ D := sr (by
      change dist s (0:ℝ) < r
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hs]; exact lt.1.1)
    have bv : v ∈ B := sb (by
      change dist s (0:ℝ) < b
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hs]
      exact lt.1.2)
    obtain ⟨p,hp,ep⟩ := inc (show (q.1,u) ∈ A ×ˢ D from ⟨hq.1,du⟩)
    have ej : atHeight j q.1 s = j.j (q.1,u) := dite_eq_left u.property
    have ec : atHeight c q.1 s = c.j (q.1,v) := dite_eq_left v.property
    have read : c.j (coords j c q.1 s) = j.j (q.1,u) :=
      (coords_apply j c _ _ ⟨p,ep.trans ej.symm⟩).trans ej
    have val (m : q.1 ∈ V) : coords j c q.1 s = (q.1,v) :=
      c.product.1.injective (read.trans (eq _ m _ bv u rfl))
    have small : p.2.val < j.width := short _ hp.2
    refine ⟨⟨?_,fun m => by rw [val m]; exact m⟩,?_⟩
    · intro m
      rw [c.product.1.injective (read.trans ep.symm)] at m
      have h := j.product.1.injective ((eq _ m _ hp.2 ⟨_,p.2.property.1,small⟩ rfl).trans ep)
      exact (congrArg Prod.fst h) ▸ m
    · intro m
      rw [val m]
      exact ⟨c.product.1.injective (ec.symm.trans (coords_apply c c _ _ ⟨_,ec.symm⟩).symm),rfl⟩
  have scaled (t : unitInterval) := control ((1-t.val)^2 * q.2.val)
    (mul_nonneg (sq_nonneg _) q.2.property)
    (mul_le_of_le_one_left q.2.property (by
      nlinarith [t.property.1,t.property.2]))
  have mem (t : unitInterval) : path j c t q ∈ band c V ↔ q.1 ∈ V :=
    (heightBand c V _ _).trans (scaled t).1
  intro t
  refine ⟨(mem t).trans (mem a).symm,fun h => ?_⟩
  have m := (mem a).mp h
  unfold path
  rw [((scaled t).2 m).1,((control _ q.2.property le_rfl).2 m).1]

end Base

theorem relativeCollars : RelativeCollars.{u} := by
  intro n L N i c j A cl agree
  have : CompactSpace L.X := L.closed.1
  have := N.smooth.topologicalManifold.hausdorff
  have ci : Continuous i := by
    rw [show i = fun x => c.j (x,⟨0,le_rfl,c.pos⟩) from funext fun x => (c.base x).symm]
    exact c.product.1.continuous.comp (continuous_id.prodMk continuous_const)
  have ii : Function.Injective i := by
    intro x y e
    exact congrArg Prod.fst (c.product.1.injective
      ((c.base x).trans (e.trans (c.base y).symm)))
  let zero : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  let R := {p : L.X × Ico (0:ℝ) c.width |
    ∀ s : Ico (0:ℝ) j.width, s.val = p.2.val → j.j (p.1,s) = c.j p}
  have inc : (i ⁻¹' A) ×ˢ {zero} ⊆ interior R := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = zero := ht
    exact mem_interior_iff_mem_nhds.mpr (agree x hx)
  obtain ⟨V,B,ov,ob,sv,sb,prod⟩ := generalized_tube_lemma (cl.preimage ci).isCompact
    isCompact_singleton isOpen_interior inc
  let D := B ∩ {s | s.val < j.width}
  have od : IsOpen D := ob.inter (isOpen_lt continuous_subtype_val continuous_const)
  have md : zero ∈ D := ⟨sb (mem_singleton _),j.pos⟩
  let W := band c V
  have wo : IsOpen W := c.product.1.isOpenMap _ (ov.prod isOpen_univ)
  have rb : range i ⊆ W ∪ Aᶜ := by
    rintro _ ⟨x,rfl⟩
    by_cases m : i x ∈ A
    · exact Or.inl ⟨(x,zero),⟨sv m,mem_univ zero⟩,c.base x⟩
    exact Or.inr m
  obtain ⟨η,_,_,supp,U,uo,ru,one⟩ := Differential.fixedCutoff N.smooth (range i) (W ∪ Aᶜ)
    (isCompact_range ci) (wo.union cl.isOpen_compl) rb
  have us : closure U ⊆ W ∪ Aᶜ := by
    apply Subset.trans _ supp
    apply closure_mono
    intro x hx
    exact show (η x).val ≠ 0 from (one x hx).trans_ne one_ne_zero
  let K : Set (L.X × Height) := univ ×ˢ {foot}
  have move : Moves N K (W ∪ Uᶜ) (path j c 0) (path c c 0) (path j c 1) (path c c 1) := by
    apply propagate
    intro a
    apply commonStep (W := W) _ _ a uo (isCompact_univ.prod isCompact_singleton)
    · rintro _ ⟨⟨x,s⟩,⟨_,hs⟩,rfl⟩
      obtain rfl : s = foot := hs
      rw [path_base]
      exact ru (mem_range_self x)
    · rintro ⟨x,s⟩ ⟨_,hs⟩
      obtain rfl : s = foot := hs
      simp
    · rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ e
      obtain rfl : s = foot := hs
      obtain rfl : t = foot := ht
      rw [path_base,path_base] at e
      exact Prod.ext (ii e) rfl
    · rintro ⟨x,s⟩ ⟨_,hs⟩
      obtain rfl : s = foot := hs
      exact path_regular j c x a
    · rintro ⟨x,s⟩ ⟨_,hs⟩
      obtain rfl : s = foot := hs
      exact path_regular c c x a
    · rintro ⟨x,s⟩ ⟨_,hs⟩
      obtain rfl : s = foot := hs
      exact alignedPaths c j od md (fun _ h => h.2)
        (fun y hy t ht => show (y,t) ∈ R from
          interior_subset (prod (show (y,t) ∈ V ×ˢ B from ⟨hy,ht.1⟩))) x a
  obtain ⟨f,g,df,⟨dg,b,db,lb,rb'⟩,_,same,hf,hg⟩ := move
  have dF := diffComp (M := N) df (show IsDiffeomorphism N.smooth N.smooth b from
    ⟨db,g,dg,rb',lb⟩)
  obtain ⟨k,dk,lk,rk⟩ := dF.2
  let F : N.X ≃ₜ N.X :=
    { toFun := b ∘ f
      invFun := k
      left_inv := lk
      right_inv := rk
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (dF.1 x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (dk x).1 }
  have fixed (x) (h : x ∈ W ∪ Uᶜ) : F x = x := (congrArg b (same h)).trans (lb x)
  have near (x) : ∀ᶠ p : L.X × Height in 𝓝 (x,foot),
      F (atHeight j p.1 p.2.val) = atHeight c p.1 p.2.val := by
    filter_upwards [hf (x,foot) ⟨mem_univ _,rfl⟩,hg (x,foot) ⟨mem_univ _,rfl⟩,
      start_mem j c x,start_mem c c x] with p ep eq mp mq
    simp only [Function.comp_apply,path_zero j c p mp,path_one] at ep
    simp only [Function.comp_apply,path_zero c c p mq,path_one] at eq
    exact (congrArg b (ep.trans eq.symm)).trans (lb _)
  have uniform : ∀ᶠ s : Height in 𝓝 foot, ∀ x ∈ (univ : Set L.X),
      F (atHeight j x s.val) = atHeight c x s.val := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact (continuous_swap.continuousAt (x := (foot,x))).eventually (near x)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨F,min ε j.width,dF,?_,?_,lt_min hε j.pos,min_le_right _ _,?_⟩
  · have sub : {x | F x ≠ x} ⊆ closure U ∩ Wᶜ := by
      intro x hx
      exact ⟨subset_closure (by by_contra h; exact hx (fixed _ (.inr h))),
        fun h => hx (fixed _ (.inl h))⟩
    intro x hx
    have m := closure_minimal sub (isClosed_closure.inter wo.isClosed_compl) hx
    exact (us m.1).resolve_left m.2
  · intro x
    simpa using (near x).self_of_nhds
  · intro x s t eq lt
    have hb : (⟨s.val,s.property.1⟩ : Height) ∈ Metric.ball foot ε := by
      change dist s.val (0:ℝ) < ε
      rw [Real.dist_eq,sub_zero,abs_of_nonneg s.property.1]
      exact lt_of_lt_of_le lt (min_le_left _ _)
    have e : F (atHeight j x s.val) = atHeight c x s.val := hball hb x (mem_univ _)
    rw [atHeight,dite_eq_left s.property,congrArg (atHeight c x) eq,atHeight,
      dite_eq_left t.property] at e
    exact e

end Synchronized

theorem wallExtension : wallExtensionType.{u} :=
  wallExtension_of_local localAdjustment Synchronized.relativeCollars

end JointTopology.RelativeTrace
