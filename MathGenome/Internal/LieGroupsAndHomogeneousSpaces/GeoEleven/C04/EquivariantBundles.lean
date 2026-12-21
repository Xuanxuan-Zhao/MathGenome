import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.EquivariantBundles
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import Batteries.Tactic.OpenPrivate

open Function Set Topology MulOpposite
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace GeoEleven.EquivariantBundles

open Specs.GeoEleven.EquivariantBundles
open Specs.GeoEleven.AssociatedBundle
open Specs.GeoEleven.BundleCharts

open private mk_eq_iff base_unit smooth_unit
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle

private abbrev inducedAction (G : Type*) [Group G] (H : Subgroup G)
    (V : Type*) [MulAction H V] :
    letI := Specs.GeoEleven.CosetPrincipal.rightMulAction H
    MulAction G (Total H G V) :=
  letI := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let move (a : G) : Total H G V → Total H G V :=
    Quotient.lift (fun x : G × V => mk (H := H) (a * x.1) x.2) (by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, hg, hv⟩
      change g * (h : G) = g' at hg
      exact mk_eq_iff.mpr ⟨h, by change a * g * (h : G) = a * g'; rw [mul_assoc, hg], hv⟩)
  { smul := move
    one_smul := by
      rintro ⟨g, v⟩
      change mk (H := H) (1 * g) v = mk g v
      rw [one_mul]
    mul_smul := by
      rintro a b ⟨g, v⟩
      change mk (H := H) ((a * b) * g) v = mk (a * (b * g)) v
      rw [mul_assoc] }

set_option maxHeartbeats 1000000 in
theorem induce : induceType := by
  classical
  intro EG EH EB G V 𝕜 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hp
  letI := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let Q := Total H G V
  let β : Q → G ⧸ H := base (proj H) hp.2.2.2.1
  letI act : MulAction G Q := inducedAction G H V
  let c (b : G ⧸ H) := (hp.2.2.2.2 b).choose
  have cover (b : G ⧸ H) : b ∈ (c b).baseSet := (hp.2.2.2.2 b).choose_spec
  let n := Module.finrank ℝ V
  let coords : V ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  letI : SecondCountableTopology V := coords.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  obtain ⟨hT, hS, C, hC, hβ, _, hmk, hlift, d, hd, _, hinv, _, _⟩ :=
    GeoEleven.AssociatedBundle.associatedBundle (EF := V) (F := V) (proj H) hp c (fun b => ⟨b, cover b⟩)
  letI := C
  letI := hC
  have torsor (g g' : G) (h : proj H g = proj H g') :
      ∃! a : H, op a • g = g' := by
    refine ⟨⟨g⁻¹ * g', QuotientGroup.eq.mp h⟩, mul_inv_cancel_left _ _, ?_⟩
    intro a ha
    exact Subtype.ext (eq_inv_mul_of_mul_eq ha)
  have fibers b := GeoEleven.AssociatedBundle.associatedFiberModule
    (𝕜 := 𝕜) (V := V) (proj H) hp.2.2.2.1 hp.2.1 torsor hl b
  let A b : AddCommGroup (Fiber β b) := (fibers b).choose
  let M b : @Module 𝕜 (Fiber β b) _ (A b).toAddCommMonoid := (fibers b).choose_spec.choose
  letI : ∀ b, AddCommGroup (Fiber β b) := A
  letI : ∀ b, Module 𝕜 (Fiber β b) := M
  have frames (b : G ⧸ H) (g : G) (hg : proj H g = b) :
      ∃ L : V ≃ₗ[𝕜] Fiber β b, ∀ v, (L v).val = mk (H := H) g v := by
    obtain ⟨L, hL⟩ := (fibers b).choose_spec.choose_spec g hg
    exact ⟨L, fun v => congrArg Subtype.val (hL v)⟩
  have move (a g : G) (v : V) : a • mk (H := H) g v = mk (a * g) v := rfl
  have over (a : G) (q : Q) : β (a • q) = a • β q := by
    obtain ⟨⟨g, v⟩, rfl⟩ := Quotient.exists_rep q
    rfl
  have smooth : ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, EB × V) ∞ G Q := by
    constructor
    intro x
    let i := β x.2
    let D := 𝓘(ℝ, EG).prod 𝓘(ℝ, EB × V)
    let S : Set (G × Q) := Prod.snd ⁻¹' (d i).chart.source
    have hx : x ∈ S := by
      change x.2 ∈ (d i).chart.source
      rw [(d i).source_eq, hd]
      exact cover i
    have hS' : IsOpen S := (d i).chart.open_source.preimage continuous_snd
    have hcoord : ContMDiffOn D (𝓘(ℝ, EB).prod 𝓘(ℝ, V)) ∞
        (fun y : G × Q => (d i).chart y.2) S :=
      (d i).smooth_toFun.comp contMDiff_snd.contMDiffOn (fun _ hy => hy)
    have hsection : ContMDiffOn D 𝓘(ℝ, EG) ∞
        (fun y : G × Q => unitSection (c i) ((d i).chart y.2).1) S :=
      (smooth_unit (c i)).comp (fun y hy => (hcoord y hy).fst) (by
        intro y hy
        have h := (d i).chart.map_source hy
        rw [(d i).target_eq, hd] at h
        exact h.1)
    have hsecond : ContMDiffOn D 𝓘(ℝ, V) ∞ (fun y : G × Q => ((d i).chart y.2).2) S :=
      fun y hy => (hcoord y hy).snd
    have hformula := hmk.comp_contMDiffOn
      ((contMDiff_fst.contMDiffOn.mul hsection).prodMk hsecond)
    refine (hformula.contMDiffAt (hS'.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hS'.mem_nhds hx] with y hy
    have ht := (d i).chart.map_source hy
    rw [(d i).target_eq, hd] at ht
    have hrep := (hinv i ((d i).chart y.2).1 ((d i).chart y.2).2 ht.1).symm.trans
      ((d i).chart.left_inv hy)
    change y.1 • y.2 = mk (H := H)
      (y.1 * unitSection (c i) ((d i).chart y.2).1) ((d i).chart y.2).2
    rw [← move]
    exact congrArg (fun q : Q => y.1 • q) hrep.symm
  refine ⟨C, hC, hT, hS, act, A, M, ⟨inferInstance, inferInstance, hβ, ?_, smooth, over, ?_⟩,
    move, hmk, hlift, fun g => frames (proj H g) g rfl, ?_⟩
  · intro b
    have hb : b ∈ (d b).baseSet := hd b ▸ cover b
    refine ⟨⟨d b, ?_⟩, hb⟩
    intro z hz
    have hz' : z ∈ (c b).baseSet := (hd b).symm ▸ hz
    obtain ⟨L, hL⟩ := frames z (unitSection (c b) z) (base_unit (c b) hz')
    refine ⟨L.symm, ?_⟩
    intro q
    obtain ⟨v, rfl⟩ := L.surjective q
    have ht : (z, v) ∈ (d b).chart.target := (d b).target_eq ▸ ⟨hz, mem_univ _⟩
    rw [L.symm_apply_apply, hL, ← hinv b z v hz', (d b).chart.right_inv ht]
  · intro a b
    obtain ⟨g, hg⟩ := hp.2.1 b
    obtain ⟨L, hL⟩ := frames b g hg
    obtain ⟨L', hL'⟩ := frames (a • b) (a * g) (by rw [proj_smul, hg])
    refine ⟨L.symm.trans L', ?_⟩
    intro x
    obtain ⟨v, rfl⟩ := L.surjective x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hL, hL', move]
  · obtain ⟨L, hL⟩ := frames (origin H) 1 rfl
    refine ⟨L, hL, ?_⟩
    intro h v
    rw [hL, hL, move, mul_one]
    exact mk_eq_iff.mpr ⟨h, by change 1 * (h : G) = h; simp, inv_smul_smul h v⟩


theorem closedCosetData : closedCosetDataType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨hT, hS, A, B, CH, CQ, _, hHlie, hinc, hQ, _, hp, _⟩ :=
    GeoEleven.cosetPrincipalBundle (E := E) H hH
  exact ⟨hT, hS, A, B, CH, CQ, hHlie, hQ, hinc.1.1, hp⟩

theorem restrictionOperations : restrictionOperationsType := by
  intro B X Y Z 𝕜 _ p q r o _ _ _ _ _ _
  constructor
  · intro L
    constructor
    · intro h
      ext x
      exact h x
    · rintro rfl x
      rfl
  · intro f g L M hL hM N
    constructor
    · intro h
      ext x
      exact (h x).trans ((hM (L x)).trans (congrArg g (hL x))).symm
    · rintro rfl x
      exact (hM (L x)).trans (congrArg g (hL x))

private def fiberChange {B T 𝕜 : Type*} [Semiring 𝕜] (p : T → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    {b b' : B} (h : b = b') : Fiber p b ≃ₗ[𝕜] Fiber p b' := h ▸ LinearEquiv.refl 𝕜 _

private theorem fiberChange_val {B T 𝕜 : Type*} [Semiring 𝕜] (p : T → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    {b b' : B} (h : b = b') (x : Fiber p b) :
    (fiberChange (𝕜 := 𝕜) p h x).val = x.val := by
  subst b'
  rfl

set_option maxHeartbeats 1000000 in
theorem reconstruct : reconstructType := by
  classical
  intro EG EH EB G V ET T 𝕜 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ p _ _ hp b hinc c ho e he
  letI := b.finite
  letI := b.finiteReal
  letI := b.smooth_action
  letI := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  letI := originAction H p b.over
  letI act : MulAction H V := e.symm.toEquiv.mulAction H
  let F₀ (v : V) : T := (e.symm v).val
  let z (x : T) : V := (c.chart x).2
  have hsmul (h : H) (v : V) : F₀ (h • v) = (h : G) • F₀ v := by
    change (e.symm (e (h • e.symm v))).val = _
    rw [e.symm_apply_apply]
    rfl
  have hF₀z {x : T} (hx : p x = origin H) : F₀ (z x) = x := by
    rw [show z x = e ⟨x, hx⟩ from he ⟨x, hx⟩]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have hzF₀ (v : V) : z (F₀ v) = v := (he (e.symm v)).trans (e.apply_symm_apply v)
  have hF₀p (v : V) : p (F₀ v) = origin H := (e.symm v).property
  have hsF₀ (v : V) : F₀ v ∈ c.chart.source := by
    rw [c.source_eq, mem_preimage, hF₀p]
    exact ho
  have hF₀ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ET) ∞ F₀ := by
    have h := c.smooth_invFun.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, V)
        (𝓘(ℝ, EB).prod 𝓘(ℝ, V)) ∞ (fun v : V => (origin H, v)))
      (fun v => c.target_eq ▸ ⟨ho, mem_univ v⟩)
    convert h using 1
    funext v
    rw [← c.chart.left_inv (hsF₀ v)]
    congr 1
    exact Prod.ext (hF₀p v ▸ c.over_base (F₀ v) (hsF₀ v)) (hzF₀ v)
  have hformula (h : H) (v : V) : h • v = z ((h : G) • F₀ v) := by
    rw [← hsmul, hzF₀]
  have hsmooth : ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, V) ∞ H V := by
    constructor
    have hh : ContMDiff (𝓘(ℝ, EH).prod 𝓘(ℝ, V)) 𝓘(ℝ, ET) ∞
        (fun x : H × V => (x.1 : G) • F₀ x.2) :=
      (hinc.comp contMDiff_fst).smul (hF₀.comp contMDiff_snd)
    have hh' := (c.smooth_toFun.comp_contMDiff hh (fun x => by
      rw [← hsmul]; exact hsF₀ _)).snd
    convert hh' using 1
    exact funext (fun x : H × V => hformula x.1 x.2)
  letI := hsmooth
  have hlinear (h : H) : ∃ L : V ≃ₗ[𝕜] V, ∀ v, L v = h • v := by
    obtain ⟨D, hD⟩ := b.linear (h : G) (origin H)
    let D' := D.trans (fiberChange (𝕜 := 𝕜) p (subgroup_fixed H h))
    have hD' (x : Fiber p (origin H)) : (D' x).val = (h : G) • x.val :=
      (fiberChange_val p _ _).trans (hD x)
    refine ⟨e.symm.trans (D'.trans e), fun v => ?_⟩
    change e (D' (e.symm v)) = h • v
    rw [← he, hD', hformula]
  obtain ⟨C, hC, _, _, actQ, A, M, bundleQ, move, hmk, hlift, frames, _⟩ := induce H hlinear hp
  let Q := Total H G V
  let β : Q → G ⧸ H := base (proj H) hp.2.2.2.1
  letI := C
  letI := actQ
  letI := A
  letI := M
  let F : Q → T := Quotient.lift (fun x : G × V => x.1 • F₀ x.2) (by
    rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, hg, hv⟩
    change g * (h : G) = g' at hg
    rw [← hg, ← hv, hsmul, mul_smul]
    simp)
  have Fmk (g : G) (v : V) : F (mk (H := H) g v) = g • F₀ v := rfl
  have Fbase (g : G) (v : V) : p (F (mk (H := H) g v)) = proj H g := by
    rw [Fmk, b.over, hF₀p]
    exact congrArg (proj H) (mul_one g)
  have invBase (w : T) (g : G) (hg : proj H g = p w) :
      p (g⁻¹ • w) = origin H := by
    rw [b.over, ← hg, ← proj_smul, inv_mul_cancel]
  have right (w : T) (g : G) (hg : proj H g = p w) :
      F (mk (H := H) g (z (g⁻¹ • w))) = w := by
    rw [Fmk, hF₀z (invBase w g hg), smul_inv_smul]
  have bij : Bijective F := by
    constructor
    · intro x y h
      obtain ⟨⟨g, v⟩, rfl⟩ := Quotient.exists_rep x
      obtain ⟨⟨g', v'⟩, rfl⟩ := Quotient.exists_rep y
      change F (mk (H := H) g v) = F (mk (H := H) g' v') at h
      have hg := (Fbase g v).symm.trans ((congrArg p h).trans (Fbase g' v'))
      let a : H := ⟨g⁻¹ * g', QuotientGroup.eq.mp hg⟩
      have ha : g * (a : G) = g' := mul_inv_cancel_left _ _
      have hf : F₀ v = F₀ (a • v') := by
        rw [Fmk, Fmk, ← ha, mul_smul, ← hsmul] at h
        simpa using congrArg (fun w : T => g⁻¹ • w) h
      have hv : v = a • v' := by simpa only [hzF₀] using congrArg z hf
      exact mk_eq_iff.mpr ⟨a, ha, by rw [hv, inv_smul_smul]⟩
    · intro w
      obtain ⟨g, hg⟩ := hp.2.1 (p w)
      exact ⟨mk g (z (g⁻¹ • w)), right w g hg⟩
  have smoothF : ContMDiff 𝓘(ℝ, EB × V) 𝓘(ℝ, ET) ∞ F := by
    intro x
    obtain ⟨W, hW, l, hls, hl⟩ := hlift x
    apply (contMDiffAt_subtype_iff (x := (⟨x, hW⟩ : W))).mp
    have hh : ContMDiff 𝓘(ℝ, EB × V) 𝓘(ℝ, ET) ∞
        (fun y : W => (l y).1 • F₀ (l y).2) := hls.fst.smul (hF₀.comp hls.snd)
    have hfun : (fun y : W => (l y).1 • F₀ (l y).2) = fun y : W => F y.val :=
      funext fun y => (Fmk _ _).symm.trans (congrArg F (hl y))
    rw [hfun] at hh
    exact hh.contMDiffAt
  let E := Equiv.ofBijective F bij
  have inverse (w : T) (g : G) (hg : proj H g = p w) :
      E.symm w = mk (H := H) g (z (g⁻¹ • w)) := by
    apply E.injective
    exact (E.apply_symm_apply w).trans (right w g hg).symm
  have smoothInv : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EB × V) ∞ E.symm := by
    intro w
    obtain ⟨d, hd⟩ := hp.2.2.2.2 (p w)
    let S : Set T := p ⁻¹' d.baseSet
    let g := unitSection d ∘ p
    have hS : IsOpen S := d.baseSet.isOpen.preimage b.smooth_proj.continuous
    have hg : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, EG) ∞ g S :=
      (smooth_unit d).comp b.smooth_proj.contMDiffOn (fun _ hx => hx)
    have hgp (x : T) (hx : x ∈ S) : proj H (g x) = p x := base_unit d hx
    have hk : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ (fun x : T => (g x)⁻¹ • x) S :=
      hg.inv.smul contMDiff_id.contMDiffOn
    have hz' : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, V) ∞ (fun x : T => z ((g x)⁻¹ • x)) S :=
      fun x hx => ((c.smooth_toFun.comp hk (fun y hy => by
        change (g y)⁻¹ • y ∈ c.chart.source
        rw [c.source_eq, mem_preimage, invBase y (g y) (hgp y hy)]
        exact ho)) x hx).snd
    have hh := hmk.comp_contMDiffOn (hg.prodMk hz')
    exact (hh.congr (fun x hx => inverse x (g x) (hgp x hx))).contMDiffAt (hS.mem_nhds hd)
  let D : Q ≃ₘ⟮𝓘(ℝ, EB × V), 𝓘(ℝ, ET)⟯ T := ⟨E, smoothF, smoothInv⟩
  refine ⟨act, hsmooth, hformula, C, hC, actQ, A, M, bundleQ, move, D, ?_, ?_, Fmk, inverse⟩
  · intro q
    obtain ⟨g, rfl⟩ := hp.2.1 q
    obtain ⟨L, hL⟩ := frames g
    obtain ⟨K, hK⟩ := b.linear g (origin H)
    have hgo : g • origin H = proj H g := congrArg (proj H) (mul_one g)
    let K' := K.trans (fiberChange (𝕜 := 𝕜) p hgo)
    have hK' (x : Fiber p (origin H)) : (K' x).val = g • x.val :=
      (fiberChange_val p _ _).trans (hK x)
    refine ⟨L.symm.trans (e.symm.trans K'), ?_⟩
    intro x
    obtain ⟨v, rfl⟩ := L.surjective x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hK', hL]
    exact (Fmk g v).symm
  · intro g q
    obtain ⟨⟨a, v⟩, rfl⟩ := Quotient.exists_rep q
    change F (g • mk (H := H) a v) = g • F (mk a v)
    rw [move, Fmk, Fmk, mul_smul]


set_option maxHeartbeats 1200000 in
theorem morphismCorrespondence : morphismCorrespondenceType := by
  classical
  intro EG EH EB G V ET T 𝕜 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ p _ _ hp B ET' V' T' _ _ _ _ _ _ _ _ _ p' _ _ B'
  letI := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  letI := originAction H p B.over
  letI := originAction H p' B'.over
  letI := B.smooth_action
  letI := B'.smooth_action
  letI := B.finiteReal
  let Maps := {f : T → T' // ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, ET') ∞ f ∧
    LinearOver (𝕜 := 𝕜) p p' id f ∧ ∀ (g : G) x, f (g • x) = g • f x}
  let Inter := {L : Fiber p (origin H) →ₗ[𝕜] Fiber p' (origin H) //
    ∀ (h : H) x, L (h • x) = h • L x}
  let eval (f : Maps) := (f.property.2.1 (origin H)).choose
  have heval (f : Maps) (x : Fiber p (origin H)) : (eval f x).val = f.val x.val :=
    (f.property.2.1 (origin H)).choose_spec x
  let R (f : Maps) : Inter := ⟨eval f, fun h x => Subtype.ext (by
    change (eval f (h • x)).val = (h : G) • (eval f x).val
    rw [heval, heval]
    exact f.property.2.2 (h : G) x.val)⟩
  have back_base (g : G) (b : G ⧸ H) (hg : proj H g = b) : g⁻¹ • b = origin H := by
    rw [← hg, ← proj_smul, inv_mul_cancel]
  let back (g : G) (x : T) (hg : proj H g = p x) : Fiber p (origin H) :=
    ⟨g⁻¹ • x, (B.over g⁻¹ x).trans (back_base g (p x) hg)⟩
  have hback (g : G) (x : T) (hg : proj H g = p x) : (back g x hg).val = g⁻¹ • x := rfl
  let lift (x : T) := (hp.2.1 (p x)).choose
  have hlift (x : T) : proj H (lift x) = p x := (hp.2.1 (p x)).choose_spec
  let ext (L : Inter) (x : T) : T' := lift x • (L.val (back (lift x) x (hlift x))).val
  have frame (L : Inter) (x : T) (g g' : G) (hg : proj H g = p x) (hg' : proj H g' = p x) :
      g • (L.val (back g x hg)).val = g' • (L.val (back g' x hg')).val := by
    let h : H := ⟨g⁻¹ * g', QuotientGroup.eq.mp (hg.trans hg'.symm)⟩
    have hh : g * (h : G) = g' := mul_inv_cancel_left _ _
    have hb : back g' x hg' = h⁻¹ • back g x hg := by
      apply Subtype.ext
      change g'⁻¹ • x = (h : G)⁻¹ • g⁻¹ • x
      rw [← hh, mul_inv_rev, mul_smul]
    rw [hb, L.property, ← hh, mul_smul]
    change g • (L.val (back g x hg)).val = g • ((h : G) • ((h : G)⁻¹ • (L.val (back g x hg)).val))
    rw [smul_inv_smul]
  have useFrame (L : Inter) (x : T) (g : G) (hg : proj H g = p x) :
      ext L x = g • (L.val (back g x hg)).val := frame L x (lift x) g (hlift x) hg
  have hext (L : Inter) (x : Fiber p (origin H)) : ext L x.val = (L.val x).val := by
    rw [useFrame L x.val 1 x.property.symm, one_smul]
    congr 2
    exact Subtype.ext (by simp [back])
  have equivariant (L : Inter) (a : G) (x : T) : ext L (a • x) = a • ext L x := by
    let g := lift x
    have hg := hlift x
    have hag : proj H (a * g) = p (a • x) := by rw [proj_smul, hg, B.over]
    have hback' : back (a * g) (a • x) hag = back g x hg := by
      apply Subtype.ext
      change (a * g)⁻¹ • (a • x) = g⁻¹ • x
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    rw [useFrame L (a • x) (a * g) hag, useFrame L x g hg, hback', mul_smul]
  have linear (L : Inter) : LinearOver (𝕜 := 𝕜) p p' id (ext L) := by
    intro b
    obtain ⟨g, hg⟩ := hp.2.1 b
    obtain ⟨D, hD⟩ := B.linear g⁻¹ b
    obtain ⟨D', hD'⟩ := B'.linear g (origin H)
    have hfwd : g • origin H = b := (congrArg (proj H) (mul_one g)).trans hg
    let K := D.trans (fiberChange (𝕜 := 𝕜) p (back_base g b hg))
    let K' := D'.trans (fiberChange (𝕜 := 𝕜) p' hfwd)
    refine ⟨K'.toLinearMap.comp (L.val.comp K.toLinearMap), ?_⟩
    intro x
    have hx : proj H g = p x.val := hg.trans x.property.symm
    have hK : K x = back g x.val hx :=
      Subtype.ext ((fiberChange_val p _ _).trans (hD x))
    rw [useFrame L x.val g hx]
    change (K' (L.val (K x))).val = _
    rw [hK]
    exact (fiberChange_val p' _ _).trans (hD' _)
  obtain ⟨c, hc⟩ := B.charts (origin H)
  obtain ⟨c', hc'⟩ := B'.charts (origin H)
  obtain ⟨e, he⟩ := c.coord (origin H) hc
  obtain ⟨e', he'⟩ := c'.coord (origin H) hc'
  have hcoord' (x : Fiber p' (origin H)) : c'.chart x.val = (origin H, e' x) := by
    have hs : x.val ∈ c'.chart.source := by rw [c'.source_eq, mem_preimage, x.property]; exact hc'
    exact Prod.ext ((c'.over_base x.val hs).trans x.property) (he' x)
  have smooth (L : Inter) : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, ET') ∞ (ext L) := by
    let l : V →ₗ[𝕜] V' := e'.toLinearMap.comp (L.val.comp e.symm.toLinearMap)
    let lr : V →L[ℝ] V' := (l.restrictScalars ℝ).toContinuousLinearMap
    intro x
    obtain ⟨d, hd⟩ := hp.2.2.2.2 (p x)
    let S : Set T := p ⁻¹' d.baseSet
    let s := unitSection d ∘ p
    have hS : IsOpen S := d.baseSet.isOpen.preimage B.smooth_proj.continuous
    have hs : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, EG) ∞ s S :=
      (smooth_unit d).comp B.smooth_proj.contMDiffOn (fun _ hy => hy)
    have hπ (y : T) (hy : y ∈ S) : proj H (s y) = p y := base_unit d hy
    have ht : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ (fun y : T => (s y)⁻¹ • y) S :=
      hs.inv.smul contMDiff_id.contMDiffOn
    have hz : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, V) ∞
        (fun y : T => (c.chart ((s y)⁻¹ • y)).2) S :=
      fun y hy => ((c.smooth_toFun.comp ht (fun z hz => by
        change (s z)⁻¹ • z ∈ c.chart.source
        rw [c.source_eq, mem_preimage, B.over, back_base (s z) (p z) (hπ z hz)]
        exact hc)) y hy).snd
    have hl := lr.contMDiff.comp_contMDiffOn hz
    have hpair : ContMDiffOn 𝓘(ℝ, ET) (𝓘(ℝ, EB).prod 𝓘(ℝ, V')) ∞
        (fun y : T => (origin H, lr ((c.chart ((s y)⁻¹ • y)).2))) S :=
      contMDiff_const.contMDiffOn.prodMk hl
    have hout := c'.smooth_invFun.comp hpair (fun _ _ => c'.target_eq ▸ ⟨hc', mem_univ _⟩)
    refine ((hs.smul hout).congr ?_).contMDiffAt (hS.mem_nhds hd)
    intro y hy
    rw [useFrame L y (s y) (hπ y hy)]
    have harg : (origin H, lr ((c.chart ((s y)⁻¹ • y)).2)) =
        c'.chart (L.val (back (s y) y (hπ y hy))).val := by
      rw [hcoord']
      congr 1
      change e' (L.val (e.symm ((c.chart ((s y)⁻¹ • y)).2))) = _
      rw [← hback (s y) y (hπ y hy), he, e.symm_apply_apply]
    have hsource : (L.val (back (s y) y (hπ y hy))).val ∈ c'.chart.source := by
      rw [c'.source_eq, mem_preimage, (L.val (back (s y) y (hπ y hy))).property]
      exact hc'
    change s y • (L.val (back (s y) y (hπ y hy))).val =
      s y • c'.chart.symm (origin H, lr ((c.chart ((s y)⁻¹ • y)).2))
    rw [harg, c'.chart.left_inv hsource]
  have injective : Injective R := by
    intro f g h
    apply Subtype.ext
    funext x
    have hh := congrArg (fun L : Inter => (L.val (back (lift x) x (hlift x))).val) h
    change (eval f (back (lift x) x (hlift x))).val =
      (eval g (back (lift x) x (hlift x))).val at hh
    rw [heval, heval] at hh
    have hh' : f.val ((lift x)⁻¹ • x) = g.val ((lift x)⁻¹ • x) := hh
    rw [f.property.2.2, g.property.2.2] at hh'
    exact (MulAction.injective (lift x)⁻¹) hh'
  have surjective : Surjective R := by
    intro L
    let f : Maps := ⟨ext L, smooth L, linear L, equivariant L⟩
    refine ⟨f, Subtype.ext ?_⟩
    ext x
    exact (heval f x).trans (hext L x)
  exact ⟨Equiv.ofBijective R ⟨injective, surjective⟩, heval⟩

end GeoEleven.EquivariantBundles
