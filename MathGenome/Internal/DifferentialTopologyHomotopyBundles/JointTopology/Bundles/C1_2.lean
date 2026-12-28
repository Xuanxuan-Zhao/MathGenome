import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrames

noncomputable section
namespace JointTopology.Bundles.FrameEquivalence
open Frames Specs.Geo0702.Core.Principal Bundle Set
open scoped Bundle
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {K G X Y P Q Z : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace Z] {n : ℕ} {V W : VBundle K X} {m : Option V.Metric}
  {l : Option W.Metric} {B : PrincipalBundle G X P} {D : PrincipalBundle G X Q}
  {ρ : G →* GeneralLinear K n} {b : Bool}

structure Model (ρ : G →* GeneralLinear K n) (b : Bool) : Prop where
  embedding : Topology.IsEmbedding ρ
  range : ∀ a : GeneralLinear K n, (∀ u v, standardForm b (a u) (a v) =
    standardForm b u v) → ∃ g, ρ g = a
  preserves : ∀ g u v, standardForm b (ρ g u) (ρ g v) = standardForm b u v

lemma localCont {f : Z → Y} (h : ∀ z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
    Continuous (fun w : U => f w.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U,o,hz,c⟩ := h z
  exact ((continuousOn_iff_continuous_domRestrict.mpr c) z hz).continuousAt (o.mem_nhds hz)

lemma frameBase (V : VBundle K X) : Continuous (Frame.base (V := V)) :=
  Operations.chartBase V Frame.base (matrix V)

def eval (p : Frame V) (v : Std K V.rank) : V.Total := ⟨p.base,p.iso v⟩

lemma eval_cont (V : VBundle K X) : Continuous (Function.uncurry (eval (V := V))) := by
  apply localCont
  intro z
  let e := trivializationAt V.F V.E z.1.base
  let U := {w : Frame V × Std K V.rank | w.1.base ∈ e.baseSet}
  refine ⟨U,e.open_baseSet.preimage ((frameBase V).comp continuous_fst),
    FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have t : Continuous (fun w : U => frameCoordinates V e w.val.1 w.property) := by
    have h0 : Continuous (fun w : U => (⟨w.val.1,w.property⟩ : {p : Frame V // p.base ∈ e.baseSet})) := continuous_subtype_val.fst.subtype_mk _
    have h1 := (chart_out V Frame.base (matrix V) e).snd.comp h0
    rw [continuous_induced_rng]
    exact h1
  have h := from_std V e ((frameBase V).comp continuous_subtype_val.fst)
    (fun w : U => w.property) (gl_eval t continuous_subtype_val.snd)
  simpa only [Function.comp_def,frameCoordinates,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using! h

lemma intoFrame (a : Z → Frame V) (ha : Continuous fun z => (a z).base)
    (hc : ∀ v, Continuous fun z => eval (a z) v) : Continuous a := by
  apply chart_in V Frame.base (matrix V) a ha
  intro e he
  exact continuous_matrix fun i j => (continuous_apply i).comp (to_std V e
    (fun y => y.property) ((hc (Pi.single j 1)).comp continuous_subtype_val))

lemma inverse_cont (x : Z → X) (hx : Continuous x)
    (a : ∀ z, Std K V.rank ≃ₗ[K] V.E (x z))
    (ha : ∀ v, Continuous fun z => (⟨x z,a z v⟩ : V.Total))
    (v : ∀ z, V.E (x z)) (hv : Continuous fun z => (⟨x z,v z⟩ : V.Total)) :
    Continuous fun z => (a z).symm (v z) := by
  apply localCont
  intro z
  let e := trivializationAt V.F V.E (x z)
  let U := x ⁻¹' e.baseSet
  refine ⟨U,e.open_baseSet.preimage hx,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have h : Continuous fun w : U => (a w.val).trans (coordinates V e (x w.val) w.property) :=
    gl_cont fun u => to_std V e (fun w => w.property) ((ha u).comp continuous_subtype_val)
  have k := gl_eval (gl_symm h) (to_std V e (fun w => w.property) (hv.comp continuous_subtype_val))
  simpa only [LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply] using k


lemma coord_cont (M : Model ρ b) (r : V.rank = n) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, Std K n ≃ₗ[K] V.E (x z))
    (ha : ∀ v, Continuous fun z => (⟨x z,a z v⟩ : V.Total))
    (g : Z → G) (hg : ∀ v, Continuous fun z => (⟨x z,a z (ρ (g z) v)⟩ : V.Total)) :
    Continuous g := by
  subst n
  apply M.embedding.continuous_iff.mpr
  apply gl_cont
  intro v
  simpa only [Function.comp_def,LinearEquiv.symm_apply_apply] using
    inverse_cont x hx a ha (fun z => a z (ρ (g z) v)) (hg v)

lemma model_group (M : Model ρ b) : IsTopologicalGroup G where
  continuous_mul := by
    apply M.embedding.continuous_iff.mpr
    simp only [Function.comp_def,map_mul]
    apply gl_cont
    intro v
    change Continuous fun z : G × G => ρ z.1 (ρ z.2 v)
    exact gl_eval (M.embedding.continuous.comp continuous_fst) (gl_eval (M.embedding.continuous.comp continuous_snd) (continuous_const (y := v)))
  continuous_inv := by
    apply M.embedding.continuous_iff.mpr
    simp only [Function.comp_def,map_inv]
    exact gl_symm M.embedding.continuous

lemma relate (M : Model ρ b) (hm : m.isSome = b) (x : X)
    (a d : Std K n ≃ₗ[K] V.E x)
    (ha : ∀ u v, form m x (a u) (a v) = standardForm m.isSome u v)
    (hd : ∀ u v, form m x (d u) (d v) = standardForm m.isSome u v) :
    ∃ g, ∀ v, a (ρ g v) = d v := by
  subst b
  obtain ⟨g,h⟩ := M.range (d.trans a.symm) (by
    intro u v
    rw [← ha,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hd])
  exact ⟨g,fun v => by rw [h,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]⟩

lemma frameEq {a d : Frame V} (h : ∀ v, eval a v = eval d v) : a = d := by
  obtain ⟨x,a⟩ := a
  obtain ⟨y,d⟩ := d
  have e : x = y := congrArg V.proj (h 0)
  subst y
  have : a = d := by
    ext v
    exact TotalSpace.mk_inj.mp (h v)
  rw [this]

/- The same chart construction works for all frames and for the subspace of
   orthonormal frames. A local section supplies the origin for group coordinates. -/
lemma principal {ρ : G →* GeneralLinear K V.rank} (M : Model ρ b) (hm : m.isSome = b)
    (i : P → Frame V) (hi : Topology.IsEmbedding i)
    (A : RightAction G P) (act : ∀ p g, i (A.act p g) = right V (i p) (ρ g))
    (good : ∀ p u v, form m (i p).base ((i p).iso u) ((i p).iso v) =
      standardForm m.isSome u v)
    (sections : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ s : C(U,P), ∀ z, (i (s z)).base = z.val) :
    ∃ B : PrincipalBundle G X P, B.proj = (fun p => (i p).base) ∧ B.action.act = A.act ∧
      ∃ L : Link ρ B V m, ∀ p v, L.ev p v = eval (i p) v := by
  let π₀ := fun p => (i p).base
  have hp : Continuous π₀ := (frameBase V).comp hi.continuous
  have pa (p g) : π₀ (A.act p g) = π₀ p := by unfold π₀; rw [act]; rfl
  have ac (p g v) : eval (i (A.act p g)) v = eval (i p) (ρ g v) := by rw [act]; rfl
  have hc : Continuous (fun z : P × G => A.act z.1 z.2) := by
    apply hi.continuous_iff.mpr
    apply intoFrame
    · exact (hp.comp continuous_fst).congr fun z => (pa _ _).symm
    intro v
    exact ((eval_cont V).comp ((hi.continuous.comp continuous_fst).prodMk
      (gl_eval (M.embedding.continuous.comp continuous_snd) (continuous_const (y := v))))).congr
      fun z => (ac _ _ _).symm
  have trans (p q) (h : π₀ p = π₀ q) : ∃ g, A.act p g = q := by
    suffices ∃ g, right V (i p) (ρ g) = i q by
      obtain ⟨g,hg⟩ := this
      exact ⟨g,hi.injective ((act _ _).trans hg)⟩
    have hp' := good p
    have hq' := good q
    unfold π₀ at h
    generalize i p = a at h hp' ⊢
    generalize i q = d at h hq' ⊢
    obtain ⟨x,a⟩ := a
    obtain ⟨y,d⟩ := d
    change x = y at h
    subst y
    obtain ⟨g,hg⟩ := relate M hm x a d hp' hq'
    exact ⟨g,frameEq fun v => congrArg (fun t => (⟨x,t⟩ : V.Total)) (hg v)⟩
  have free (p) : Function.Injective (A.act p) := by
    intro g h e
    apply M.embedding.injective
    apply LinearEquiv.ext; intro v
    apply (i p).iso.injective
    apply (TotalSpace.mk_inj (F := V.F) (E := V.E)).mp
    exact (ac p g v).symm.trans (by rw [e,ac]; rfl)
  have charts (x : X) : ∃ c : PrincipalChart π₀ A, x ∈ c.baseSet := by
    obtain ⟨U,o,hx,s,hs⟩ := sections x
    let t : π₀ ⁻¹' U → U := fun z => ⟨π₀ z.val,z.property⟩
    have ht : Continuous t := (hp.comp continuous_subtype_val).subtype_mk _
    choose g hg using fun z : π₀ ⁻¹' U => trans (s (t z)) z.val (hs (t z))
    have cg : Continuous g := by
      apply coord_cont (V := V) M rfl _ (hp.comp (s.continuous.comp ht))
        (fun z => (i (s (t z))).iso)
      · intro v
        exact (eval_cont V).comp ((hi.continuous.comp (s.continuous.comp ht)).prodMk continuous_const)
      · intro v
        apply ((eval_cont V).comp ((hi.continuous.comp continuous_subtype_val).prodMk
          (continuous_const (y := v)))).congr
        intro z
        exact (congrArg (fun p => eval (i p) v) (hg z).symm).trans (ac _ _ _)
    let j : U × G → π₀ ⁻¹' U := fun w => ⟨A.act (s w.1) w.2, by
      change π₀ _ ∈ U
      rw [pa,show π₀ (s w.1) = w.1.val from hs _]
      exact w.1.property⟩
    have tj (w) : t (j w) = w.1 := Subtype.ext ((pa _ _).trans (hs _))
    let e : (π₀ ⁻¹' U) ≃ₜ (U × G) :=
      { toFun := fun z => (t z,g z)
        invFun := j
        left_inv := fun z => Subtype.ext (hg z)
        right_inv := fun w => Prod.ext (tj w) (free (s w.1) (by
          change A.act (s w.1) (g (j w)) = _
          have h := hg (j w)
          rw [tj] at h
          exact h))
        continuous_toFun := ht.prodMk cg
        continuous_invFun := (hc.comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _ }
    refine ⟨⟨U,o,e,fun _ => rfl,?_⟩,hx⟩
    intro z k hk
    let w : π₀ ⁻¹' U := ⟨A.act z.val k,hk⟩
    have eq : t w = t z := Subtype.ext (pa _ _)
    have hw := hg w
    rw [eq] at hw
    change g w = g z * k
    apply free (s (t z))
    rw [hw,← A.act_mul,hg]
  let B : PrincipalBundle G X P :=
    ⟨model_group M,π₀,hp,A,hc,pa,univ,fun x => by
      obtain ⟨c,h⟩ := charts x
      exact ⟨c,mem_univ _,h⟩⟩
  refine ⟨B,rfl,rfl,⟨rfl,fun p => eval (i p),
    (eval_cont V).comp ((hi.continuous.comp continuous_fst).prodMk continuous_snd),ac,?_⟩,
    fun _ _ => rfl⟩
  rintro _ p rfl
  exact ⟨(i p).iso,fun _ => rfl,good p⟩

lemma point (B : PrincipalBundle G X P) (x : X) : ∃ p, B.proj p = x := by
  obtain ⟨c,_,h⟩ := B.covers x
  exact ⟨_,c.section_proj ⟨x,h⟩⟩

lemma section_cont {B : PrincipalBundle G X P} (c : PrincipalChart B.proj B.action)
    (x : Z → c.baseSet) (h : Continuous x) : Continuous (fun z => c.section (x z)) :=
  continuous_subtype_val.comp (c.trivialization.symm.continuous.comp (h.prodMk continuous_const))

namespace Link
variable (L : Link ρ B V m)
lemma base (p v) : (L.ev p v).1 = B.proj p := by
  obtain ⟨_,h,_⟩ := L.linear _ p rfl
  rw [h]

lemma inj (p) : Function.Injective (L.ev p) := by
  obtain ⟨a,h,_⟩ := L.linear _ p rfl
  intro v w e
  rw [h,h] at e
  exact a.injective (TotalSpace.mk_inj.mp e)

lemma onto (z : V.Total) : ∃ p v, L.ev p v = z := by
  obtain ⟨p,h⟩ := point B z.1
  obtain ⟨a,ha,_⟩ := L.linear _ p h
  exact ⟨p,a.symm z.2,by rw [ha,LinearEquiv.apply_symm_apply]⟩

/- In each principal chart, a local section and inverse frame coordinates
   give a continuous local right inverse to evaluation. -/
lemma descent (f : V.Total → Z) (h : Continuous fun t : P × Std K n => f (L.ev t.1 t.2)) :
    Continuous f := by
  have hp : Continuous V.proj := FiberBundle.continuous_proj V.F V.E
  apply localCont
  intro z
  obtain ⟨c,_,hz⟩ := B.covers z.1
  let U := V.proj ⁻¹' c.baseSet
  let x : U → c.baseSet := fun w => ⟨w.val.1,w.property⟩
  have hs := section_cont (B := B) c x ((hp.comp continuous_subtype_val).subtype_mk _)
  choose a ha _ using fun w : U => L.linear _ _ (c.section_proj (x w))
  refine ⟨U,c.isOpen_baseSet.preimage hp,hz,?_⟩
  have hv : Continuous (fun w : U => (a w).symm w.val.2) := by
    have r := L.rank
    subst n
    apply inverse_cont (V := V) (fun w : U => w.val.1) (hp.comp continuous_subtype_val)
      a _ (fun w => w.val.2) continuous_subtype_val
    intro v
    exact (L.cont.comp (hs.prodMk (continuous_const (y := v)))).congr fun w => ha w v
  apply (h.comp (hs.prodMk hv)).congr
  intro w
  change f (L.ev (c.section (x w)) _) = _
  rw [ha,LinearEquiv.apply_symm_apply]

lemma quotient :
    ∃ e : AssociatedTotal B (standardPerm ρ) ≃ₜ V.Total,
      ∀ p v, e (associatedMk B (standardPerm ρ) p v) = L.ev p v := by
  let R := associatedSetoid B (standardPerm ρ)
  let f : AssociatedTotal B (standardPerm ρ) → V.Total :=
    Quotient.lift (s := R) (Function.uncurry L.ev) (by
      rintro ⟨p,v⟩ ⟨q,w⟩ ⟨g,h,k⟩
      change q = B.action.act p g at h
      change w = ρ g⁻¹ v at k
      subst q w
      change L.ev p v = L.ev _ _
      rw [L.act,map_inv]
      exact congrArg _ (LinearEquiv.apply_symm_apply (ρ g) v).symm)
  have hi : Function.Injective f := by
    intro a d
    induction a using Quotient.inductionOn with
    | _ a =>
      induction d using Quotient.inductionOn with
      | _ d =>
        intro e
        change L.ev a.1 a.2 = L.ev d.1 d.2 at e
        obtain ⟨g,hg,_⟩ := API.uniqueAction B a.1 d.1 (by rw [← L.base a.1 a.2,e,L.base])
        apply Quotient.sound
        refine ⟨g,hg.symm,?_⟩
        change d.2 = ρ g⁻¹ a.2
        rw [← hg,L.act] at e
        rw [map_inv]
        exact (LinearEquiv.eq_symm_apply _).mpr (L.inj _ e.symm)
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨p,v,rfl⟩ := L.onto z
    exact ⟨associatedMk B (standardPerm ρ) p v,rfl⟩
  let e := Equiv.ofBijective f ⟨hi,sur⟩
  refine ⟨⟨e,(isQuotientMap_quotient_mk' (s := R)).continuous_iff.mpr L.cont,?_⟩,fun _ _ => rfl⟩
  apply L.descent
  exact (isQuotientMap_quotient_mk' (s := R)).continuous.congr fun z =>
    (e.symm_apply_apply (Quotient.mk R z)).symm

variable (J : Link ρ D W l)
lemma toVector (hm : m.isSome = l.isSome) (i : PrincipalIso B D) :
    ∃ e : VIso m l, ∀ p v, e.map (L.ev p v) = J.ev (i.toHomeomorph p) v := by
  choose s hs using point B
  choose a ha ma using fun x => L.linear x _ (hs x)
  choose d hd md using fun x => J.linear x _ ((i.over_base (s x)).trans (hs x))
  let e := fun x => (a x).symm.trans (d x)
  let f := fun z : V.Total => (⟨z.1,e z.1 z.2⟩ : W.Total)
  let t := fun z : W.Total => (⟨z.1,(e z.1).symm z.2⟩ : V.Total)
  have hf (p v) : f (L.ev p v) = J.ev (i.toHomeomorph p) v := by
    obtain ⟨g,hg,_⟩ := API.uniqueAction B _ _ (hs (B.proj p))
    calc
      _ = f (L.ev (s (B.proj p)) (ρ g v)) := by rw [← L.act,hg]
      _ = J.ev (i.toHomeomorph (s (B.proj p))) (ρ g v) := by
        rw [ha,hd]
        simp only [f,e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
      _ = _ := by rw [← J.act,← i.equivariant,hg]
  have ht (q v) : t (J.ev q v) = L.ev (i.toHomeomorph.symm q) v := by
    obtain ⟨p,rfl⟩ := i.toHomeomorph.surjective q
    rw [Homeomorph.symm_apply_apply,← hf]
    simp only [t,f,LinearEquiv.symm_apply_apply]
  have cf := L.descent f ((J.cont.comp
    ((i.toHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd)).congr
      fun z => (hf _ _).symm)
  have ct := J.descent t ((L.cont.comp
    ((i.toHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)).congr
      fun z => (ht _ _).symm)
  refine ⟨⟨⟨e,cf,ct⟩,?_⟩,hf⟩
  intro x v w
  simp only [e,LinearEquiv.trans_apply,md,← hm]
  rw [← ma x,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma separates (M : Model ρ b) {p q} (h : ∀ v, L.ev p v = L.ev q v) : p = q := by
  obtain ⟨g,hg,_⟩ := API.uniqueAction B p q (by rw [← L.base p 0,h,L.base])
  subst q
  have he : g = 1 := by
    apply M.embedding.injective
    rw [map_one]
    apply LinearEquiv.ext
    intro v
    exact L.inj p ((L.act p g v).symm.trans (h v).symm)
  rw [he,B.action.act_one]

lemma detect (M : Model ρ b) (s : Z → P) (hs : Continuous (B.proj ∘ s))
    (he : ∀ v, Continuous fun z => L.ev (s z) v) : Continuous s := by
  apply localCont
  intro z
  obtain ⟨c,_,hz⟩ := B.covers (B.proj (s z))
  let U := (B.proj ∘ s) ⁻¹' c.baseSet
  let x : U → c.baseSet := fun w => ⟨B.proj (s w.val),w.property⟩
  have hc := section_cont (B := B) c x ((hs.comp continuous_subtype_val).subtype_mk _)
  choose a ha _ using fun w : U => L.linear _ _ (c.section_proj (x w))
  choose g hg using fun w : U => (API.uniqueAction B _ (s w.val) (c.section_proj (x w))).exists
  have cg : Continuous g := by
    apply coord_cont (V := V) M L.rank (fun w : U => B.proj (s w.val))
      (hs.comp continuous_subtype_val) a
    · intro v
      exact (L.cont.comp (hc.prodMk (continuous_const (y := v)))).congr fun w => ha w v
    intro v
    apply ((he v).comp continuous_subtype_val).congr
    intro w
    exact (congrArg (fun p => L.ev p v) (hg w).symm).trans
      ((L.act _ _ _).trans (ha w _))
  exact ⟨U,c.isOpen_baseSet.preimage hs,hz,(B.continuous_action.comp (hc.prodMk cg)).congr hg⟩

lemma toPrincipal (M : Model ρ b) (hl : l.isSome = b) (hm : m.isSome = b)
    (e : VIso m l) :
    ∃ i : PrincipalIso B D, ∀ p v, e.map (L.ev p v) = J.ev (i.toHomeomorph p) v := by
  have h (p : P) : ∃ q, D.proj q = B.proj p ∧ ∀ v, e.map (L.ev p v) = J.ev q v := by
    obtain ⟨q,hq⟩ := point D (B.proj p)
    obtain ⟨a,ha,ma⟩ := L.linear _ p rfl
    obtain ⟨d,hd,md⟩ := J.linear _ q hq
    obtain ⟨g,hg⟩ := relate M hl _ d (a.trans (e.equiv _)) md (by
      intro v w
      rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,e.preserves,ma,hm,hl])
    refine ⟨D.action.act q g,(D.proj_act q g).trans hq,?_⟩
    intro v
    rw [ha,J.act,hd,hg]
    rfl
  choose s hs he using h
  have cs : Continuous s := by
    apply J.detect M s (B.continuous_proj.congr fun p => (hs p).symm)
    intro v
    exact (e.continuous.comp (L.cont.comp (continuous_id.prodMk
      (continuous_const (y := v))))).congr fun p => he p v
  have act (p g) : s (B.action.act p g) = D.action.act (s p) g := by
    apply J.separates M
    intro v
    rw [← he,L.act,he,J.act]
  obtain ⟨i,hi⟩ := Associated.iso B D ⟨⟨s,cs⟩,hs,act⟩
  exact ⟨i,fun p v => by rw [hi]; exact he p v⟩

/- The square with evaluation determines the vector isomorphism by onto,
   and the principal isomorphism by separates. Thus identity and composite
   squares give the identity and composition laws in either direction. -/
lemma isoEquiv (M : Model ρ b) (hm : m.isSome = b) (hl : l.isSome = b) :
    ∃ E : PrincipalIso B D ≃ VIso m l, ∀ i p v,
      (E i).map (L.ev p v) = J.ev (i.toHomeomorph p) v := by
  choose f hf using L.toVector J (hm.trans hl.symm)
  have inj : Function.Injective f := by
    intro i j h
    have eq : i.toHomeomorph = j.toHomeomorph := by
      ext p
      apply J.separates M
      intro v
      rw [← hf,← hf,h]
    cases i; cases j; congr
  have sur : Function.Surjective f := by
    intro e
    obtain ⟨i,hi⟩ := L.toPrincipal J M hl hm e
    refine ⟨i,?_⟩
    have eq : (f i).equiv = e.equiv := by
      funext x
      apply LinearEquiv.ext
      intro v
      apply (TotalSpace.mk_inj (F := W.F) (E := W.E)).mp
      change (f i).map (⟨x,v⟩ : V.Total) = e.map (⟨x,v⟩ : V.Total)
      obtain ⟨p,u,h⟩ := L.onto ⟨x,v⟩
      rw [← h,hf,hi]
    generalize f i = d at eq ⊢
    rcases d with ⟨⟨d,_,_⟩,_⟩
    rcases e with ⟨⟨e,_,_⟩,_⟩
    change d = e at eq
    subst e
    rfl
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

lemma changeBase (hm : m.isSome = b) (f : C(Y,X)) :
    ∃ l : Option (V.pullback f).Metric, l.isSome = b ∧
      (∀ y u v, form l y u v = form m (f y) u v) ∧
      ∃ J : Link ρ (Specs.Geo0702.Core.Principal.pullback B f f.continuous) (V.pullback f) l,
        ∀ p v, Operations.lift V f (J.ev p v) = L.ev p.val.2 v := by
  let l := m.map (Operations.pullMetric V f)
  have h : l.isSome = m.isSome := by cases m <;> rfl
  have t : ∀ y u v, form l y u v = form m (f y) u v := by intro y u v; cases m <;> rfl
  choose a ha ma using fun p : PullbackTotal B f => L.linear _ _ p.property.symm
  let ev := fun (p : PullbackTotal B f) v => (⟨p.val.1,a p v⟩ : (V.pullback f).Total)
  have lift (p v) : Operations.lift V f (ev p v) = L.ev p.val.2 v := (ha p v).symm
  refine ⟨l,h.trans hm,t,⟨L.rank,ev,?_,?_,?_⟩,lift⟩
  · apply Operations.into V f (continuous_subtype_val.comp continuous_fst).fst
    exact (L.cont.comp ((continuous_subtype_val.comp continuous_fst).snd.prodMk
      continuous_snd)).congr fun z => (lift _ _).symm
  · intro p g v
    let q := (Specs.Geo0702.Core.Principal.pullback B f f.continuous).action.act p g
    have eq := (lift q v).trans ((L.act p.val.2 g v).trans (lift p (ρ g v)).symm)
    have k : a q v = a p (ρ g v) := TotalSpace.mk_inj.mp eq
    change (⟨p.val.1,a q v⟩ : (V.pullback f).Total) = ⟨_,_⟩
    rw [k]
  · rintro _ p rfl
    exact ⟨a p,fun _ => rfl,fun v w => (t _ _ _).trans (by rw [h]; exact ma p v w)⟩

end Link

namespace Construction
variable (B : PrincipalBundle G X P)

def chart (i : X) := (B.covers i).choose
lemma mem (i : X) : i ∈ (chart B i).baseSet := (B.covers i).choose_spec.2

open Classical in
def sec (i x : X) : P :=
  if h : x ∈ (chart B i).baseSet then (chart B i).section ⟨x,h⟩ else (point B x).choose

lemma proj (i x : X) : B.proj (sec B i x) = x := by
  unfold sec
  split
  · exact PrincipalChart.section_proj _ _
  · exact (point B x).choose_spec

lemma secCont (i : X) (x : Z → X) (hx : Continuous x)
    (h : ∀ z, x z ∈ (chart B i).baseSet) : Continuous (fun z => sec B i (x z)) := by
  exact (section_cont (B := B) (chart B i) (fun z => ⟨x z,h z⟩) (hx.subtype_mk _)).congr
    fun z => by rw [sec,dite_eq_left (h z)]

open Classical in
def delta (p q : P) : G :=
  if h : B.proj p = B.proj q then (API.uniqueAction B p q h).exists.choose else 1

lemma act (p q) (h : B.proj p = B.proj q) : B.action.act p (delta B p q) = q := by
  rw [delta,dite_eq_left h]
  exact (API.uniqueAction B p q h).exists.choose_spec

lemma uniq (p q g) (h : B.action.act p g = q) : delta B p q = g := by
  have hp : B.proj p = B.proj q := by rw [← h,B.proj_act]
  exact (API.uniqueAction B p q hp).unique (act B _ _ hp) h

lemma comp (p q t) (h : B.proj p = B.proj q) (k : B.proj q = B.proj t) :
    delta B p q * delta B q t = delta B p t := by
  symm
  apply uniq
  rw [← B.action.act_mul,act B p q h,act B q t k]

lemma deltaCont (p q : Z → P) (hp : Continuous p) (hq : Continuous q)
    (h : ∀ z, B.proj (p z) = B.proj (q z)) :
    Continuous (fun z => delta B (p z) (q z)) := by
  obtain ⟨g,hg⟩ := Associated.division B p q hp hq h
  exact g.continuous.congr fun z => (uniq B _ _ _ (hg z)).symm

variable (ρ : G →* GeneralLinear K n) (M : Model ρ b)
/- Coordinates change from i to j by the element taking section j to
   section i. Values outside the overlap play no role in the core. -/
def change (i j x : X) := delta B (sec B j x) (sec B i x)

def core (M : Model ρ b) : VectorBundleCore K X (Std K n) X where
  baseSet i := (chart B i).baseSet
  isOpen_baseSet i := (chart B i).isOpen_baseSet
  indexAt := id
  mem_baseSet_at := mem B
  coordChange i j x := (ρ (change B i j x)).toContinuousLinearEquiv.toContinuousLinearMap
  coordChange_self i x _ v := by
    change ρ (delta B _ _) v = v
    rw [uniq B _ _ _ (B.action.act_one _),map_one]
    rfl
  coordChange_comp i j k x _ v := by
    change ρ (change B j k x) (ρ (change B i j x) v) = ρ (change B i k x) v
    have e : change B j k x * change B i j x = change B i k x :=
      comp B _ _ _ (by rw [proj,proj]) (by rw [proj,proj])
    rw [← e,map_mul]
    rfl
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
    intro v
    let U := (chart B i).baseSet ∩ (chart B j).baseSet
    have h : Continuous (fun w : U => change B i j w.val) :=
      deltaCont B _ _ (secCont B j _ continuous_subtype_val (fun w => w.property.2))
        (secCont B i _ continuous_subtype_val (fun w => w.property.1)) (by intro; rw [proj,proj])
    exact gl_eval (M.embedding.continuous.comp h) (continuous_const (y := v))

def bundle (M : Model ρ b) : VBundle K X where
  F := Std K n
  E := (core B ρ M).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Std K n))
  smulE := fun _ => inferInstanceAs (ContinuousSMul K (Std K n))


def coord (i : X) (p : P) := delta B (sec B i (B.proj p)) p

def value (M : Model ρ b) (p : P) (v : Std K n) : (bundle B ρ M).Total :=
  ⟨B.proj p,ρ (coord B (B.proj p) p) v⟩

lemma valueCont (M : Model ρ b) : Continuous (Function.uncurry (value B ρ M)) := by
  apply localCont
  intro z
  let i := B.proj z.1
  let U := {w : P × Std K n | B.proj w.1 ∈ (chart B i).baseSet}
  refine ⟨U,(chart B i).isOpen_baseSet.preimage (B.continuous_proj.comp continuous_fst),
    mem B i,?_⟩
  have hx : Continuous (fun w : U => B.proj w.val.1) :=
    B.continuous_proj.comp continuous_subtype_val.fst
  have hc : Continuous (fun w : U => coord B i w.val.1) :=
    deltaCont B _ _ (secCont B i _ hx (fun w => w.property)) continuous_subtype_val.fst
      (fun _ => proj B _ _)
  let e := (core B ρ M).localTriv i
  have hv := gl_eval (M.embedding.continuous.comp hc) continuous_subtype_val.snd
  apply (e.continuousOn_symm.comp_continuous (hx.prodMk hv)
    (fun w => ⟨w.property,mem_univ _⟩)).congr
  intro w
  let p := w.val.1
  let x := B.proj p
  have hw : x ∈ e.baseSet := w.property
  change (⟨x,e.symm x (ρ (coord B i p) w.val.2)⟩ : (bundle B ρ M).Total) = _
  rw [VectorBundleCore.localTriv_symm_apply _ _ hw]
  have h : change B i x x * coord B i p = coord B x p :=
    comp B _ _ _ (by rw [proj,proj]) (proj B i x)
  change (⟨x,ρ (change B i x x) (ρ (coord B i p) w.val.2)⟩ : (bundle B ρ M).Total) =
    ⟨x,ρ (coord B x p) w.val.2⟩
  rw [← h,map_mul]
  rfl

lemma pairingPos (u : Std K n) (h : u ≠ 0) : 0 < RCLike.re (pairing u u) := by
  have eq (z : K) : RCLike.re (star z * z) = RCLike.normSq z := by
    rw [RCLike.mul_re,RCLike.star_def,RCLike.conj_re,RCLike.conj_im,
      neg_mul,sub_neg_eq_add,RCLike.normSq_apply]
  unfold pairing
  rw [map_sum]
  simp_rw [eq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => RCLike.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,RCLike.normSq_pos.mpr hi⟩

lemma pairingCont {v w : Z → Std K n} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun z => pairing (v z) (w z) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).star.mul
    ((continuous_apply i).comp hw)

def metric (M : Model ρ true) : (bundle B ρ M).Metric where
  inner _ v w := pairing (𝕜 := K) (n := n) v w
  symm _ v w := by
    unfold pairing
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul,star_star]
  add _ v w u := by
    unfold pairing
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  smul _ v c w := by
    simp only [pairing,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  pos _ v h := pairingPos (K := K) (n := n) v h
  continuous := by
    let V := bundle B ρ M
    let T := (V.sum V).Total
    have hd : Continuous (fun z : T => ((⟨z.1,z.2.1⟩ : V.Total),(⟨z.1,z.2.2⟩ : V.Total))) :=
      (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous
    have hp : Continuous (fun z : T => z.1) :=
      (FiberBundle.continuous_proj V.F V.E).comp hd.fst
    apply localCont
    intro z
    let i := z.1
    let e := (core B ρ M).localTriv i
    let U := {w : T | w.1 ∈ e.baseSet}
    refine ⟨U,e.open_baseSet.preimage hp,mem B i,?_⟩
    have h1 := (e.continuousOn.comp_continuous (hd.fst.comp continuous_subtype_val)
      (fun w : U => e.mem_source.mpr w.property)).snd
    have h2 := (e.continuousOn.comp_continuous (hd.snd.comp continuous_subtype_val)
      (fun w : U => e.mem_source.mpr w.property)).snd
    apply (pairingCont h1 h2).congr
    intro w
    exact M.preserves (change B w.val.1 i w.val.1) w.val.2.1 w.val.2.2

lemma existsLink (M : Model ρ b) :
    ∃ (V : VBundle K X) (m : Option V.Metric), m.isSome = b ∧ Nonempty (Link ρ B V m) := by
  let V := bundle B ρ M
  have metricExists : ∃ m : Option V.Metric, m.isSome = b ∧
      ∀ (x : X) (v w : Std K n), form m x v w = standardForm b v w := by
    cases b
    · exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · exact ⟨some (metric B ρ M),rfl,fun _ _ _ => rfl⟩
  obtain ⟨m,hm,hform⟩ := metricExists
  have hr : V.rank = n := by
    change Module.finrank K (Fin n → K) = n
    rw [Module.finrank_pi,Fintype.card_fin]
  refine ⟨V,m,hm,⟨⟨hr,value B ρ M,valueCont B ρ M,?_,?_⟩⟩⟩
  · intro p g v
    have e : delta B (sec B (B.proj p) (B.proj p)) (B.action.act p g) =
        coord B (B.proj p) p * g := by
      apply uniq
      unfold coord
      rw [← B.action.act_mul,act B _ p (proj B _ _)]
    unfold value coord
    rw [B.proj_act,e,map_mul]
    rfl
  · rintro _ p rfl
    refine ⟨ρ (coord B (B.proj p) p),fun _ => rfl,?_⟩
    intro v w
    rw [hm]
    exact (hform _ _ _).trans (M.preserves _ _ _)

end Construction

lemma correspondence (M : Model ρ b) : Correspondence ρ b := by
  refine ⟨fun B => Construction.existsLink B ρ M,?_⟩
  intro X P _ _ B V m hm L
  exact ⟨L.quotient,fun hl J => L.isoEquiv J M hm hl,fun f => L.changeBase hm f⟩

lemma generalModel (K : Type) [RCLike K] (n : ℕ) :
    Model (MonoidHom.id (GeneralLinear K n)) false :=
  ⟨Topology.IsEmbedding.id,fun a _ => ⟨a,rfl⟩,fun _ _ _ => rfl⟩

lemma orthoModel (K : Type) [RCLike K] (n : ℕ) :
    Model (isometryGroup K n).subtype true :=
  ⟨Topology.IsEmbedding.subtypeVal,
    fun a h => ⟨⟨a,h⟩,rfl⟩,fun g => g.property⟩

/-- TOP06-1.2. A linked pair presents the two corresponding objects.
Comparing links over the same vector bundle via the identity vector
isomorphism identifies the principal bundle with its full frame bundle.
Comparing over the same principal bundle gives the inverse comparison. -/
theorem frameEquivalence : statement := by
  intro K _
  refine ⟨fun n => ⟨correspondence (generalModel K n),correspondence (orthoModel K n)⟩,?_⟩
  intro X _ V
  constructor
  · apply principal (V := V) (m := none) (generalModel K V.rank) rfl id
      Topology.IsEmbedding.id (frameAction V) (fun _ _ => rfl) (fun _ _ _ => rfl)
    intro x
    let e := trivializationAt V.F V.E x
    let a := fun y : e.baseSet => (coordinates V e y.val y.property).symm
    refine ⟨e.baseSet,e.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,
      ⟨fun y => ⟨y.val,a y⟩,frame_cont V e a ?_⟩,fun _ => rfl⟩
    apply gl_cont
    intro v
    exact (continuous_const (y := v)).congr fun y =>
      ((coordinates V e y.val y.property).apply_symm_apply v).symm
  · intro m
    apply principal (V := V) (m := some m) (orthoModel K V.rank) rfl
      (Subtype.val : OrthoFrame V m → Frame V) Topology.IsEmbedding.subtypeVal
      (orthoAction V m) (fun _ _ => rfl) (fun p => p.property)
    intro x
    let e := trivializationAt V.F V.E x
    obtain ⟨a,ha,hc,_⟩ := metricCharts V e m
    exact ⟨e.baseSet,e.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,
      ⟨fun y => ⟨⟨y.val,a y⟩,ha y⟩,hc.subtype_mk _⟩,fun _ => rfl⟩

end JointTopology.Bundles.FrameEquivalence
