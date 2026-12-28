import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_7

noncomputable section
namespace JointTopology.Bundles.Lifting
open Specs.Geo0702.Core.Principal SmoothManifolds.ModelData Reduction Classification
open JointTopology.Homotopy.HCG JointTopology.Homotopy.HReplacements
open unitInterval
universe u
variable {E Y X : Type u} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]

private theorem compare (r : C(E,Y)) (b : Y) (lift : Covering.Lifts r (PathsTo r b)) :
    comparison r b := by
  unfold comparison
  intro A Z i k
  let back (z : K Z) : mappingPath r :=
    forgetK.symm ⟨((forgetK z).val.1,forgetK.symm (forgetK z).val.2),(forgetK z).property.1⟩
  have cb : Continuous back := by
    have c : Continuous (fun z : K Z => (forgetK z).val) :=
      continuous_subtype_val.comp continuous_forgetK
    exact continuous_toK ((c.fst.prodMk (continuous_toK c.snd)).subtype_mk _)
  have ci : Continuous i := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  refine ⟨⟨⟨⟨fun z => forgetK.symm (k z),
    fun z => forgetK.symm ⟨back z,(forgetK z).property.2⟩,
    fun _ => rfl,fun _ => rfl⟩,?_,continuous_toK (cb.subtype_mk _)⟩,fun _ => rfl⟩,
    ci,continuous_toK (ci.comp continuous_forgetK),?_⟩
  · have c : Continuous (fun z : hofib r b => (forgetK (forgetK z).val).val) :=
      continuous_subtype_val.comp (continuous_forgetK.comp
        (continuous_subtype_val.comp continuous_forgetK))
    exact continuous_toK (g := k) ((c.fst.prodMk (continuous_forgetK.comp c.snd)).subtype_mk _)
  let ev : C(Z × I,Y) := ⟨fun w => w.1.val.2 w.2,
    (continuous_subtype_val.snd.comp continuous_fst).eval continuous_snd⟩
  obtain ⟨l,h0,hl,hfix⟩ := lift ev ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
    (fun z => z.property.1.symm)
  let p : C(Z,A) := ⟨fun z => ⟨l (z,1),(hl _).trans z.property.2⟩,
    (l.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let tailMap : C((Z × I) × I,Y) :=
    ⟨fun w => ev (w.1.1,σ (σ w.1.2 * σ w.2)),
      ev.continuous.comp (by fun_prop)⟩
  have ends (w : Z × I) : tailMap.curry w 0 = r (l w) ∧ tailMap.curry w 1 = b := by
    change w.1.val.2 (σ (σ w.2 * σ 0)) = _ ∧ w.1.val.2 (σ (σ w.2 * σ 1)) = _
    simp only [symm_zero,symm_one,mul_one,mul_zero,symm_symm]
    exact ⟨(hl w).symm,w.1.property.2⟩
  let h : C(Z × I,Z) := ⟨fun w => ⟨(l w,tailMap.curry w),ends w⟩,
    (l.continuous.prodMk tailMap.curry.continuous).subtype_mk _⟩
  have fix (x : A) (t : I) : l (i x,t) = x.val := hfix (i x) (fun _ _ => rfl) t
  refine ⟨p,h,fun x => Subtype.ext (fix x 1),?_,?_,
    fun x t => Subtype.ext (Prod.ext (fix x t) rfl),
    continuous_toK (p.continuous.comp continuous_forgetK),
    continuous_toK (h.continuous.comp
      ((continuous_forgetK.comp continuous_forgetK.fst).prodMk continuous_forgetK.snd))⟩
  · intro z
    refine Subtype.ext (Prod.ext (h0 z) (ContinuousMap.ext fun t => ?_))
    change z.val.2 (σ (σ 0 * σ t)) = z.val.2 t
    simp
  · intro z
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
    change z.val.2 (σ (σ 1 * σ t)) = b
    simpa using z.property.2

private theorem rectify (r : C(E,Y)) (f : C(X,Y)) (lift : Covering.Lifts r X) :
    Nonempty {g : C(X,E) // r.comp g = f} ↔ ∃ g, (r.comp g).Homotopic f := by
  constructor
  · rintro ⟨⟨g,h⟩⟩
    exact ⟨g,h.symm ▸ ContinuousMap.Homotopic.refl _⟩
  rintro ⟨g,⟨H⟩⟩
  obtain ⟨l,_,hl,_⟩ := lift ⟨fun z => H (z.2,z.1),H.continuous.comp continuous_swap⟩
    g (fun x => (H.apply_zero x).symm)
  exact ⟨⟨⟨fun x => l (x,1),l.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    ContinuousMap.ext fun x => (hl (x,1)).trans (H.apply_one x)⟩⟩

variable {G P Q : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace P]
  [TopologicalSpace Q]

private theorem strict (H : Subgroup G) (U : PrincipalBundle G Y Q)
    (D : PrincipalBundle H (Space U H) Q)
    (dp : D.proj = Quotient.mk (orbits U H))
    (da : ∀ p h, D.action.act p h = U.action.act p h.val)
    (r : C(Space U H,Y)) (hr : ⇑r = proj U H)
    (B : PrincipalBundle G X P) (f : C(X,Y))
    (e : PrincipalIso B (pullback U f f.continuous)) :
    ∃ m : Sections B H ≃ {g : C(X,Space U H) // r.comp g = f},
      ∀ s p, s.val (B.proj p) = Quotient.mk (orbits B H) p →
        (m s).val (B.proj p) = Quotient.mk (orbits U H) (e.toHomeomorph p).val.2 := by
  let a (p : P) := (e.toHomeomorph p).val.2
  have base (p : P) : (e.toHomeomorph p).val.1 = B.proj p := e.over_base p
  have act (p : P) (g : G) : a (B.action.act p g) = U.action.act (a p) g :=
    congrArg (fun z => z.val.2) (e.equivariant p g)
  let F : Space B H → Space U H := Quotient.lift (fun p => D.proj (a p)) (by
    rintro p _ ⟨h,rfl⟩
    rw [act,← da,D.proj_act])
  have cf : Continuous F :=
    (D.continuous_proj.comp (continuous_subtype_val.comp e.toHomeomorph.continuous).snd).quotient_lift _
  have over (q : Q) : r (D.proj q) = U.proj q := by rw [dp,hr]; rfl
  have square (z : Space B H) : r (F z) = f (proj B H z) := by
    induction z using Quotient.inductionOn with
    | _ p => exact (over _).trans ((e.toHomeomorph p).property.symm.trans (congrArg f (base p)))
  let m : Sections B H → {g : C(X,Space U H) // r.comp g = f} := fun s =>
    ⟨⟨fun x => F (s.val x),cf.comp s.val.continuous⟩,
      ContinuousMap.ext fun x => (square _).trans (congrArg f (s.property x))⟩
  have inj (v w : Space B H) (h : proj B H v = proj B H w) (k : F v = F w) : v = w := by
    induction v using Quotient.inductionOn with
    | _ p =>
      induction w using Quotient.inductionOn with
      | _ q =>
        change D.proj (a p) = D.proj (a q) at k
        rw [dp] at k
        obtain ⟨t,ht⟩ := Quotient.exact k
        apply Quotient.sound
        refine ⟨t,e.toHomeomorph.injective (Subtype.ext (Prod.ext ?_ ((act p t.val).trans ht)))⟩
        rw [base,B.proj_act,base]
        exact h
  refine ⟨Equiv.ofBijective m ⟨?_,?_⟩,?_⟩
  · intro s t h
    exact Subtype.ext (ContinuousMap.ext fun x =>
      inj _ _ ((s.property x).trans (t.property x).symm)
        (congrArg (fun g => g.val x) h))
  · intro g
    let T := pullback D g.val g.val.continuous
    let j : PullbackTotal D g.val → PullbackTotal U f := fun z =>
      ⟨z.val,(DFunLike.congr_fun g.property z.val.1).symm.trans
        ((congrArg r z.property).trans (over _))⟩
    let b (z : PullbackTotal D g.val) := e.toHomeomorph.symm (j z)
    have cb : Continuous b := e.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    let π := Quotient.mk (orbits B H)
    let c : C(Unit × PullbackTotal D g.val,Space B H) :=
      ⟨fun w => π (b w.2),continuous_quotient_mk'.comp (cb.comp continuous_snd)⟩
    obtain ⟨l,hl⟩ := descend T c (by
      intro t z h
      have eq : B.action.act (b z) h.val = b (T.action.act z h) := by
        apply e.toHomeomorph.injective
        rw [e.equivariant]
        unfold b
        rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
        exact Subtype.ext (Prod.ext rfl (da _ _).symm)
      exact (Quotient.sound (s := orbits B H) (a := b z) ⟨h,eq⟩).symm)
    let s : C(X,Space B H) :=
      ⟨fun x => l ((),x),l.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hs (z : PullbackTotal D g.val) : s (T.proj z) = π (b z) := hl () z
    have eb (z : PullbackTotal D g.val) : e.toHomeomorph (b z) = j z :=
      e.toHomeomorph.apply_symm_apply _
    have sec (x : X) : proj B H (s x) = x := by
      obtain ⟨z,rfl⟩ := surj T x
      rw [hs]
      change B.proj (b z) = _
      rw [← base,eb]
      rfl
    refine ⟨⟨s,sec⟩,Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
    obtain ⟨z,rfl⟩ := surj T x
    change F (s (T.proj z)) = _
    rw [hs]
    change D.proj (e.toHomeomorph (b z)).val.2 = _
    rw [eb]
    exact z.property.symm
  · intro s p h
    change F (s.val (B.proj p)) = _
    rw [h,← dp]
    rfl

theorem lifts : liftsType.{u} := by
  refine ⟨reduction,?_⟩
  intro n G _ _ S L H closed U hp ha num
  have ht := (BLieAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ (Euclidean n)) S L).1
  obtain ⟨sep,⟨A,ap,an⟩,D,dp,da,dn⟩ := BHModel.geometry S L H closed U hp ha num
  obtain ⟨r,i,j,hr,_,comm,_,_,hj,_⟩ := BHModel.model H U hp ha D dp da dn sep
  have ar : A.proj = ⇑r := ap.trans hr.symm
  have all : ∀ (Z : Type u) [TopologicalSpace Z], Covering.Lifts r Z := by
    rw [← ar]
    exact (Covering.ordinary.{u,u} A an).2.1
  refine ⟨r,A,hr,ar,an,fun b => compare r b (all _),?_⟩
  intro X P _ _ _ B f e
  obtain ⟨m,hm⟩ := strict H U D dp da r hr B f e
  obtain ⟨E,_⟩ := (reduction S L B H closed).2.1
  have iffLift := (E.symm.trans m).nonempty_congr.trans (rectify r f (all X))
  refine ⟨⟨m,hm⟩,iffLift,iffLift.trans ?_⟩
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨j.comp g,(hj.comp (ContinuousMap.Homotopic.refl g)).trans hg⟩
  · rintro ⟨g,hg⟩
    rw [← comm] at hg
    exact ⟨i.comp g,hg⟩

end JointTopology.Bundles.Lifting
