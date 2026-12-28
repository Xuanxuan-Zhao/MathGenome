import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPlane
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho

noncomputable section
namespace JointTopology.Bundles.Plane
open scoped ComplexConjugate
open Complex
universe u v

lemma im_pair (z w : ℂ) : (conj z * w).im = area z w := by
  simp [area, sub_eq_add_neg]

lemma pair_eq {a b z w : ℂ} : conj a * b = conj z * w ↔
    dot a b = dot z w ∧ area a b = area z w := by
  rw [Complex.ext_iff, im_pair, im_pair]
  rfl

def forget (g : U) : SO :=
  ⟨g.val.restrictScalars ℝ, fun z w => pair_eq.mp (g.property z w)⟩

theorem groups : groupsStatement := by
  have bij : Function.Bijective forget := by
    constructor
    · intro g h he
      exact Subtype.ext (LinearEquiv.ext fun z => congrArg (fun a : SO => a.val z) he)
    intro g
    have h (z w) := pair_eq.mpr (g.property z w)
    have lin (c z : ℂ) : g.val (c*z) = c * g.val z := by
      obtain ⟨u,hu⟩ := g.val.surjective 1
      have a := h u (c*z)
      have b := h u z
      rw [hu, map_one, one_mul] at a b
      rw [a,b,mul_left_comm]
    let f : ℂ ≃ₗ[ℂ] ℂ := {
      toEquiv := g.val.toEquiv
      map_add' := map_add g.val
      map_smul' := lin }
    exact ⟨⟨f,h⟩,Subtype.ext (LinearEquiv.ext fun _ => rfl)⟩
  let e := Equiv.ofBijective forget bij
  have hf (g : U) (z : ℂ) : (e g).val z = g.val z := rfl
  refine ⟨{ toEquiv := e
            continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
            continuous_invFun := ?_ },hf,fun _ _ _ => Iff.rfl⟩
  rw [continuous_induced_rng]
  change Continuous (fun r : SO => fun z => (e.symm r).val z)
  simp_rw [← hf, Equiv.apply_symm_apply]
  exact continuous_induced_dom
/-- Closure under composition and inversion for the two frame groups.
Their carriers reduce to the subtypes used in the homeomorphism. -/
def unitaryGroup : Subgroup (ℂ ≃ₗ[ℂ] ℂ) where
  carrier := {g | ∀ z w, conj (g z) * g w = conj z * w}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh z w => (hg (h z) (h w)).trans (hh z w)
  inv_mem' := by
    intro g hg z w
    change conj (g.symm z) * g.symm w = _
    simpa using (hg (g.symm z) (g.symm w)).symm

def rotationGroup : Subgroup (ℂ ≃ₗ[ℝ] ℂ) where
  carrier := {g | ∀ z w, dot (g z) (g w) = dot z w ∧ area (g z) (g w) = area z w}
  one_mem' := fun _ _ => ⟨rfl,rfl⟩
  mul_mem' := fun {g h} hg hh z w => pair_eq.mp
    ((pair_eq.mpr (hg (h z) (h w))).trans (pair_eq.mpr (hh z w)))
  inv_mem' := by
    intro g hg z w
    apply pair_eq.mp
    change conj (g.symm z) * g.symm w = _
    simpa using (pair_eq.mpr (hg (g.symm z) (g.symm w))).symm

def frameGroupEquiv : unitaryGroup ≃* rotationGroup where
  toEquiv := groups.choose.toEquiv
  map_mul' := by
    intro g h
    apply Subtype.ext
    apply LinearEquiv.ext
    exact (groups.choose_spec.2 g h (g * h)).mp (fun _ => rfl)


variable {X : Type u} [TopologicalSpace X] {V : JointTopology.VBundle ℝ X}

lemma atPoint {P : ∀ x, BasisAt V x → Prop} (p : LocallyFramed V P) (x : X) :
    ∃ a, P x a := by
  obtain ⟨O,_,hx,a,ha,_⟩ := p x
  exact ⟨a ⟨x,hx⟩, ha ⟨x,hx⟩⟩

def combine (D : Oriented V) : Form V ℂ :=
  fun x u v => ⟨D.metric x u v,D.volume x u v⟩

lemma positive_iff (D : Oriented V) (x : X) (a : BasisAt V x) :
    Positive V D.metric D.volume x a ↔ ∀ z w, combine D x (a z) (a w) = conj z * w := by
  simp only [Positive, Complex.ext_iff, combine, im_pair, dot]

lemma separate {h : Form V ℂ} {x : X} (a : BasisAt V x)
    (ha : ∀ z w, h x (a z) (a w) = conj z * w) {v w : V.E x}
    (eq : ∀ u, h x u v = h x u w) : v = w := by
  obtain ⟨z,rfl⟩ := a.surjective v
  obtain ⟨t,rfl⟩ := a.surjective w
  exact congrArg a (by simpa only [ha,map_one,one_mul] using eq (a 1))

def Compatible (h : Form V ℂ) (s : Action V) : Prop :=
  ∀ x c u v, h x u (s x c v) = c * h x u v

lemma compatible (H : Hermitian V) : Compatible H.inner H.act := by
  intro x c u v
  obtain ⟨a,ha,hs⟩ := atPoint H.charts x
  obtain ⟨z,rfl⟩ := a.surjective u
  obtain ⟨w,rfl⟩ := a.surjective v
  rw [hs,ha,ha,mul_left_comm]

lemma scalar {h : Form V ℂ} {s : Action V} (hs : Compatible h s)
    {x : X} (a : BasisAt V x) (ha : ∀ z w, h x (a z) (a w) = conj z * w)
    (c z : ℂ) : s x c (a z) = a (c*z) := by
  apply separate a ha
  intro u
  obtain ⟨w,rfl⟩ := a.surjective u
  rw [hs,ha,ha,mul_left_comm]

lemma match_eq (H : Hermitian V) (D : Oriented V) : Matches V H D ↔ H.inner = combine D := by
  simp only [funext_iff,Complex.ext_iff,combine,Matches]

lemma frame_iff {H : Hermitian V} {D : Oriented V} (h : Matches V H D) (x : X)
    (a : BasisAt V x) : Unitary V H.inner H.act x a ↔ Positive V D.metric D.volume x a := by
  rw [positive_iff, ← (match_eq _ _).mp h]
  exact ⟨And.left,fun ha => ⟨ha,scalar (compatible H) a ha⟩⟩

lemma local_mono {P Q : ∀ x, BasisAt V x → Prop} (p : LocallyFramed V P)
    (h : ∀ x a, P x a → Q x a) : LocallyFramed V Q := by
  intro x
  obtain ⟨O,ho,hx,a,ha,hc⟩ := p x
  exact ⟨O,ho,hx,a,fun y => h _ _ (ha y),hc⟩

def orient (H : Hermitian V) : Oriented V where
  metric x u v := (H.inner x u v).re
  volume x u v := (H.inner x u v).im
  charts := local_mono H.charts (by
    intro x a ha z w
    dsimp only
    rw [ha.1,im_pair]
    exact ⟨rfl,rfl⟩)

lemma orient_iff (H : Hermitian V) (D : Oriented V) : Matches V H D ↔ orient H = D := by
  constructor
  · intro h
    exact Oriented.ext (funext fun x => funext fun u => funext fun v => (h x u v).1)
      (funext fun x => funext fun u => funext fun v => (h x u v).2)
  rintro rfl
  exact fun _ _ _ => ⟨rfl,rfl⟩

theorem correspondence : correspondenceStatement := by
  intro B _ W
  have bij : Function.Bijective (orient (V := W)) := by
    constructor
    · intro H K eq
      have he : H.inner = K.inner := (match_eq H (orient K)).mp ((orient_iff _ _).mpr eq)
      apply Hermitian.ext he
      funext x c v
      obtain ⟨a,ha,_⟩ := atPoint K.charts x
      apply separate a ha
      intro u
      rw [compatible K, ← he, compatible H]
    intro D
    choose b hb using atPoint D.charts
    let s : Action W := fun x c v => b x (c * (b x).symm v)
    have hs : Compatible (combine D) s := by
      intro x c u v
      have h := (positive_iff D x _).mp (hb x)
      obtain ⟨z,rfl⟩ := (b x).surjective u
      obtain ⟨w,rfl⟩ := (b x).surjective v
      unfold s
      rw [LinearEquiv.symm_apply_apply,h,h,mul_left_comm]
    have hc : LocallyFramed W (Unitary W (combine D) s) := by
      apply local_mono D.charts
      intro x a ha
      have h := (positive_iff D x a).mp ha
      exact ⟨h,scalar hs a h⟩
    exact ⟨⟨combine D,s,hc⟩,(orient_iff _ _).mp ((match_eq _ _).mpr rfl)⟩
  exact ⟨Equiv.ofBijective _ bij,orient_iff⟩

theorem frames : framesStatement := by
  intro B _ W H D h
  constructor
  · let e : UF W H ≃ PF W D := Equiv.subtypeEquivRight (fun a => frame_iff h a.base a.basis)
    exact ⟨{ toEquiv := e
             continuous_toFun := continuous_subtype_val.subtype_mk _
             continuous_invFun := continuous_subtype_val.subtype_mk _ },fun _ => rfl⟩
  intro x a ha
  have hu := (frame_iff h x a).mpr ha
  refine ⟨hu,fun z => ?_⟩
  rw [hu.2]
  congr 1
  apply Complex.ext <;> simp

theorem right : rightStatement := by
  intro B _ W H D h a g r hr
  have eq : r.val = g.val.restrictScalars ℝ := LinearEquiv.ext hr
  have hu : Unitary W H.inner H.act a.val.base (r.val.trans a.val.basis) := by
    rw [eq]
    constructor
    · intro z w
      exact (a.property.1 (g.val z) (g.val w)).trans (g.property z w)
    intro c z
    change H.act _ c (a.val.basis (g.val z)) = a.val.basis (g.val (c • z))
    rw [a.property.2,map_smul]
    rfl
  exact ⟨⟨⟨_,_⟩,hu⟩,(frame_iff h _ _).mp hu,rfl,by dsimp; rw [eq]⟩

theorem isos : isosStatement := by
  intro B _ W Z H D K P h k t
  have iff (x : B) (a b : W.E x) :
      K.inner x (t.equiv x a) (t.equiv x b) = H.inner x a b ↔
      P.metric x (t.equiv x a) (t.equiv x b) = D.metric x a b ∧
      P.volume x (t.equiv x a) (t.equiv x b) = D.volume x a b := by
    rw [Complex.ext_iff,(k _ _ _).1,(k _ _ _).2,(h _ _ _).1,(h _ _ _).2]
  constructor
  · exact fun ⟨e,_⟩ x a b => (iff x a b).mp (e x a b)
  intro p
  have e := fun x a b => (iff x a b).mpr (p x a b)
  refine ⟨e,?_⟩
  intro x c a
  obtain ⟨b,hb,_⟩ := atPoint K.charts x
  apply separate b hb
  intro u
  obtain ⟨v,rfl⟩ := (t.equiv x).surjective u
  rw [e,compatible K,e,compatible H]

open Bundle
lemma local_pull {Y : Type v} [TopologicalSpace Y] (f : C(Y,X))
    {P : ∀ x, BasisAt V x → Prop} (p : LocallyFramed V P) :
    LocallyFramed (V.pullback f) (fun y => P (f y)) := by
  intro y
  obtain ⟨O,ho,hy,a,ha,hc⟩ := p (f y)
  let l : (⇑f ⁻¹' O) → O := fun t => ⟨f t.val,t.property⟩
  have cl : Continuous l := (f.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨_,ho.preimage f.continuous,hy,fun t => a (l t),fun t => ha (l t),?_⟩
  intro z
  apply (inducing_pullbackTotalSpaceEmbedding V.F V.E (⇑f)).continuous_iff.mpr
  exact continuous_subtype_val.prodMk ((hc z).comp cl)

theorem pullback : pullbackStatement := by
  intro B _ Y _ W f H D h
  exact ⟨⟨fun y => H.inner (f y),fun y => H.act (f y),local_pull f H.charts⟩,
    ⟨fun y => D.metric (f y),fun y => D.volume (f y),local_pull f D.charts⟩,
    fun y => h (f y),rfl,rfl,rfl,rfl,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

open Frames
lemma model (n : ℕ) (hn : n = 1) :
    ∃ a : ℂ ≃ₗ[ℂ] Std ℂ n, ∀ z w, pairing (a z) (a w) = conj z * w := by
  subst n
  let a : ℂ ≃ₗ[ℂ] Std ℂ 1 := {
    toFun := fun z _ => z
    invFun := fun v => v 0
    left_inv := fun _ => rfl
    right_inv := fun v => funext fun i => congrArg v (Subsingleton.elim 0 i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨a,fun z w => ?_⟩
  rw [pairing,Fin.sum_univ_one]
  rfl

theorem line : lineStatement := by
  intro B _ L m h
  obtain ⟨d,hd⟩ := model _ h
  suffices hc : LocallyFramed L.underlyingReal
      (Unitary L.underlyingReal m.inner (fun x c (v : L.E x) => c • v)) from
    ⟨⟨_,_,hc⟩,rfl,rfl⟩
  intro x
  let e := trivializationAt L.F L.E x
  obtain ⟨b,hb,cb⟩ := gs_chart L e m
  refine ⟨e.baseSet,e.open_baseSet,mem_baseSet_trivializationAt L.F L.E x,
    fun y => (d.trans (b y)).restrictScalars ℝ,?_,?_⟩
  · intro y
    constructor
    · exact fun z w => (hb y (d z) (d w)).trans (hd z w)
    · exact fun c z => (map_smul (d.trans (b y)) c z).symm
  intro z
  have hv := gl_eval cb (continuous_const (y := d z))
  have hv' := from_std L e continuous_subtype_val (fun y : e.baseSet => y.property) hv
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at hv'
  exact hv'

end JointTopology.Bundles.Plane
