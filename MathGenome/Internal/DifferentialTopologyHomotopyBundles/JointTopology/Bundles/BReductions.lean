import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReductions
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Reductions
open Frames Reduction Specs.Geo0702.Core.Principal FrameEquivalence
open scoped Matrix
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {K X P : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace P] {n k : ℕ}

theorem wedgesTheorem : wedges := by
  intro K _ n
  let b := Pi.basisFun K (Fin n)
  have h (g : isometryGroup K n) (v : Fin n → Std K n) :
      wedge (g.val ∘ v) = det g * wedge v := by rw [det, LinearEquiv.coe_det]; exact b.det_comp g.val.toLinearMap v
  refine ⟨h, fun g => ?_, fun f => ?_⟩
  · rw [h]
    exact congrArg (det g * ·) b.det_self |>.trans (mul_one _)
  · refine ⟨f b, fun v => ?_, fun c hc => ?_⟩
    · exact DFunLike.congr_fun (f.eq_smul_basis_det b) v
    · simpa only [wedge,b,Module.Basis.det_self,mul_one] using (hc b).symm

lemma det_unit (g : isometryGroup K n) : star (det g) * det g = 1 := by
  let A := LinearMap.toMatrix' g.val.toLinearMap
  have eq (v w : Std K n) : star v ⬝ᵥ (Aᴴ * A) *ᵥ w = star v ⬝ᵥ w := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simpa [A,LinearMap.toMatrix'_mulVec] using
      (show star (g.val v) ⬝ᵥ (g.val w) = star v ⬝ᵥ w from g.property v w)
  have one : Aᴴ * A = 1 := by
    ext i j
    simpa [Matrix.one_apply,Pi.single_apply,eq_comm] using eq (Pi.single i 1) (Pi.single j 1)
  simpa [det,A,Matrix.det_mul,Matrix.det_conjTranspose,LinearMap.det_toMatrix'] using
    congrArg Matrix.det one

lemma det_cont : Continuous (det (K := K) (n := n)) := by
  have h : Continuous (fun g : GeneralLinear K n => LinearMap.toMatrix' g.toLinearMap) :=
    continuous_induced_dom
  unfold det; simp only [LinearEquiv.coe_det]
  simpa [det,Function.comp_def,LinearMap.det_toMatrix'] using
    (h.comp (continuous_subtype_val (p := fun g => g ∈ isometryGroup K n))).matrix_det

lemma det_eq (g h : isometryGroup K n) :
    (QuotientGroup.mk g : isometryGroup K n ⧸ special K n) = QuotientGroup.mk h ↔
      det g = det h := by
  rw [QuotientGroup.eq]
  change LinearEquiv.det (g.val⁻¹ * h.val) = 1 ↔ _
  rw [map_mul,map_inv,inv_mul_eq_one]
  exact ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩

theorem determinantTheorem : determinant := by
  intro K _ n i
  let a (z : UnitScalars K) (j : Fin n) := if j = i then z.val else 1
  have au (z : UnitScalars K) (j) : star (a z j) * a z j = 1 := by
    unfold a
    split
    · exact z.property
    · simp
  let d (z : UnitScalars K) : isometryGroup K n :=
    ⟨{ toFun := fun v j => a z j * v j
       invFun := fun v j => star (a z j) * v j
       left_inv := fun v => funext fun j => by dsimp only; rw [← mul_assoc,au,one_mul]
       right_inv := fun v => funext fun j => by dsimp only; rw [← mul_assoc,mul_comm (a z j),au,one_mul]
       map_add' := fun v w => funext fun j => by simp [mul_add]
       map_smul' := fun c v => funext fun j => by simp [mul_left_comm] }, by
      intro v w
      apply Finset.sum_congr rfl
      intro j _
      change star (a z j * v j) * (a z j * w j) = _
      rw [star_mul,mul_assoc,← mul_assoc (star (a z j)),au,one_mul]⟩
  have cd : Continuous d := by
    apply Continuous.subtype_mk
    apply gl_cont
    intro v
    apply continuous_pi
    intro j
    change Continuous fun z : UnitScalars K => (if j = i then z.val else 1) * v j
    split <;> fun_prop
  have hd (z) : det (d z) = z.val := by
    have e : LinearMap.toMatrix' (d z).val.toLinearMap = Matrix.diagonal (a z) := by
      ext j l
      change a z j * ((Pi.single l 1 : Std K n) j) = _
      simp [Pi.single_apply,Matrix.diagonal_apply]
    rw [det,LinearEquiv.coe_det,← LinearMap.det_toMatrix',e,Matrix.det_diagonal]
    simp [a]
  let f : (isometryGroup K n ⧸ special K n) → UnitScalars K :=
    Quotient.lift (fun g => ⟨det g,det_unit g⟩)
      (fun g h r => Subtype.ext ((det_eq g h).mp (Quotient.sound r)))
  have cf : Continuous f := (det_cont.subtype_mk det_unit).quotient_lift _
  let e : (isometryGroup K n ⧸ special K n) ≃ₜ UnitScalars K :=
    { toFun := f
      invFun := fun z => QuotientGroup.mk (d z)
      left_inv := by
        intro q
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
        exact (det_eq _ _).mpr (hd _)
      right_inv := fun z => Subtype.ext (hd z)
      continuous_toFun := cf
      continuous_invFun := continuous_quotient_mk'.comp cd }
  exact ⟨e,⟨d,cd⟩,fun _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩

open FrameEquivalence.Construction Topology
section Charts
variable {G : Type} [Group G] [TopologicalSpace G] (B : PrincipalBundle G X P) (H : Subgroup G)
local notation "π" => Quotient.mk (orbits B H)

lemma openOrbit : IsOpenQuotientMap (π : P → Space B H) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  apply isOpen_coinduced.mpr
  have e : π ⁻¹' (π '' U) = ⋃ h : H, (fun p => B.action.act p h.val) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨g,hg⟩ := Quotient.exact h.symm
      exact ⟨g,hg.symm ▸ hq⟩
    · rintro ⟨g,hg⟩
      exact ⟨_,hg,(Quotient.sound (show (orbits B H).r p _ from ⟨g,rfl⟩)).symm⟩
  change IsOpen (π ⁻¹' (π '' U))
  rw [e]
  exact isOpen_iUnion fun h => hU.preimage (B.continuous_action.comp
    (continuous_id.prodMk continuous_const))

lemma coset_eq (p : P) (g h : G) :
    π (B.action.act p g) = π (B.action.act p h) ↔
      (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk h := by
  rw [QuotientGroup.eq]
  constructor
  · intro e
    obtain ⟨a,ha⟩ := Quotient.exact e
    rw [B.action.act_mul] at ha
    have eq : g * a.val = h := (uniq B p _ _ ha).symm.trans (uniq B _ _ _ rfl)
    rw [← eq,inv_mul_cancel_left]
    exact a.property
  · intro e
    exact Quotient.sound (show (orbits B H).r _ _ from
      ⟨⟨_,e⟩,by rw [B.action.act_mul, mul_inv_cancel_left]⟩)

lemma orbitChart [IsTopologicalGroup G] :
    ∃ e : {a : P × Space B H // B.proj a.1 = Reduction.proj B H a.2} ≃ₜ P × (G ⧸ H),
      (∀ a, (e a).1 = a.val.1) ∧ ∀ p g,
        (e ⟨(p,π (B.action.act p g)),(B.proj_act p g).symm⟩).2 = QuotientGroup.mk g := by
  let S := {a : P × Space B H | B.proj a.1 = Reduction.proj B H a.2}
  let f : P × (G ⧸ H) → S := fun z =>
    ⟨(z.1,π (B.action.act z.1 z.2.out)),(B.proj_act _ _).symm⟩
  have fe (p : P) (g : G) : f (p,QuotientGroup.mk g) =
      ⟨(p,π (B.action.act p g)),(B.proj_act p g).symm⟩ :=
    Subtype.ext (Prod.ext rfl ((coset_eq B H _ _ _).mpr (Quotient.out_eq _)))
  have cf : Continuous f := by
    rw [← (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk (N := H))).continuous_comp_iff]
    exact (continuous_fst.prodMk (continuous_quotient_mk'.comp B.continuous_action)
      |>.subtype_mk (fun a : P × G => show (a.1,π (B.action.act a.1 a.2)) ∈ S from
        (B.proj_act _ _).symm)).congr fun a => (fe _ _).symm
  have hi : Function.Injective f := by
    rintro ⟨p,g⟩ ⟨q,h⟩ e
    have : p = q := congrArg (fun a : S => a.val.1) e
    subst q
    exact Prod.ext rfl (by
      simpa only [Quotient.out_eq] using (coset_eq B H p g.out h.out).mp
        (congrArg (fun a : S => a.val.2) e))
  let R := (IsOpenQuotientMap.id (X := P)).prodMap (openOrbit B H)
  have rq := R.restrictPreimage S
  have inv (z : (Prod.map (id : P → P) π) ⁻¹' S) :
      f (z.val.1,QuotientGroup.mk (delta B z.val.1 z.val.2)) =
        S.restrictPreimage (Prod.map id π) z := by
    rw [fe]
    exact Subtype.ext (Prod.ext rfl (congrArg π (act B _ _ z.property)))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := rq.surjective y
    exact ⟨_,inv z⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have ce : Continuous e.symm := by
    rw [← rq.continuous_comp_iff]
    exact (continuous_subtype_val.fst.prodMk (continuous_quotient_mk'.comp
      (deltaCont B _ _ continuous_subtype_val.fst continuous_subtype_val.snd
        (fun z => z.property)))).congr fun z => e.eq_symm_apply.mpr (inv z)
  refine ⟨⟨e.symm,ce,cf⟩,fun a => ?_,fun p g => ?_⟩
  · exact congrArg (fun a : S => a.val.1) (e.apply_symm_apply a)
  · exact congrArg Prod.snd (e.symm_apply_eq.mpr (fe p g).symm)
end Charts

theorem volumeChartsTheorem : volumeCharts := by
  intro K X P _ _ _ n hn B
  let := model_group (orthoModel K n)
  obtain ⟨e,h,k⟩ := orbitChart B (special K n)
  obtain ⟨d,_,hd,_⟩ := determinantTheorem K n ⟨0,hn⟩
  refine ⟨e.trans ((Homeomorph.refl P).prodCongr d),h,fun p g => ?_⟩
  exact (congrArg (fun z => (d z).val) (k p g)).trans (hd g)

lemma scalarTrivs (B : PrincipalBundle (isometryGroup K n) X P) :
    ∃ T : Trivs B ≃ Volumes B, ∀ t p, (T t).val p = t.val p 1 := by
  let F : Trivs B → Volumes B := fun t =>
    ⟨⟨fun p => t.val p 1,t.property.1.comp (continuous_id.prodMk continuous_const)⟩,
      fun p => (t.property.2.1 p 1 1).trans (by simp),fun p g => t.property.2.2 p g 1⟩
  have hi : Function.Injective F := by
    intro t u h
    apply Subtype.ext
    funext p
    ext z
    have e : t.val p 1 = u.val p 1 := congrArg (fun v : Volumes B => v.val p) h
    calc
      _ = z • t.val p 1 := by rw [← map_smul,smul_eq_mul,mul_one]
      _ = _ := by rw [e,← map_smul,smul_eq_mul,mul_one]
  have hs : Function.Surjective F := by
    intro v
    let t (p : P) : K ≃ₗ[K] K :=
      { toFun := fun z => v.val p * z
        invFun := fun z => star (v.val p) * z
        left_inv := fun z => by dsimp only; rw [← mul_assoc,v.property.1,one_mul]
        right_inv := fun z => by dsimp only; rw [← mul_assoc,mul_comm (v.val p),v.property.1,one_mul]
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := fun _ _ => mul_left_comm _ _ _ }
    refine ⟨⟨t,(v.val.continuous.comp continuous_fst).mul continuous_snd,?_,?_⟩,?_⟩
    · intro p z w
      change star (v.val p * z) * (v.val p * w) = _
      rw [star_mul,mul_assoc,← mul_assoc (star (v.val p)),v.property.1,one_mul]
    · intro p g z
      change det g * (v.val _ * z) = v.val p * z
      rw [← mul_assoc,v.property.2]
    · exact Subtype.ext (ContinuousMap.ext fun p => mul_one _)
  exact ⟨Equiv.ofBijective F ⟨hi,hs⟩,fun _ _ => rfl⟩

lemma det_mul (a b : isometryGroup K n) : det (a*b) = det a * det b := by
  change (LinearEquiv.det (a.val * b.val) : K) = _
  rw [map_mul]
  rfl

theorem volumesTheorem : volumes := by
  intro K X P _ _ _ n hn B
  refine ⟨?_,scalarTrivs B⟩
  let H := special K n
  let q := Quotient.mk (orbits B H)
  obtain ⟨e,ef,eg⟩ := volumeChartsTheorem hn B
  let a (s : Sections B H) (p : P) := e ⟨(p,s.val (B.proj p)),(s.property _).symm⟩
  have eq (s : Sections B H) (p : P) (g : isometryGroup K n) :
      s.val (B.proj p) = q (B.action.act p g) ↔ (a s p).2.val = det g := by
    let b : {z : P × Space B H // B.proj z.1 = Reduction.proj B H z.2} :=
      ⟨(p,q (B.action.act p g)),(B.proj_act _ _).symm⟩
    constructor
    · intro h
      have : a s p = e b := congrArg e (Subtype.ext (Prod.ext rfl h))
      rw [this]
      exact eg p g
    · intro h
      have he : a s p = e b :=
        Prod.ext ((ef _).trans (ef b).symm) (Subtype.ext (h.trans (eg p g).symm))
      exact congrArg (fun z => z.val.2) (e.injective he)
  have rep (s : Sections B H) (p : P) : ∃ g, s.val (B.proj p) = q (B.action.act p g) := by
    obtain ⟨u,hu⟩ := Quotient.mk_surjective (s.val (B.proj p))
    have h : B.proj p = B.proj u := by
      change _ = Reduction.proj B H (q u)
      rw [show q u = _ from hu,s.property]
    exact ⟨delta B p u,by rw [act B _ _ h]; exact hu.symm⟩
  let F : Sections B H → Volumes B := fun s =>
    ⟨⟨fun p => (a s p).2.val,continuous_subtype_val.comp
      (e.continuous.comp ((continuous_id.prodMk (s.val.continuous.comp B.continuous_proj)).subtype_mk
        (fun p => (s.property _).symm))).snd⟩,fun p => (a s p).2.property,by
        intro p g
        obtain ⟨h,hh⟩ := rep s (B.action.act p g)
        change det g * (a s (B.action.act p g)).2.val = (a s p).2.val
        rw [(eq _ _ _).mp hh,← det_mul]
        rw [B.proj_act,B.action.act_mul] at hh
        exact ((eq _ _ _).mp hh).symm⟩
  have hi : Function.Injective F := by
    intro s t h
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    obtain ⟨p,rfl⟩ := point B x
    obtain ⟨g,hg⟩ := rep s p
    have he : (a s p).2.val = (a t p).2.val := congrArg (fun v : Volumes B => v.val p) h
    exact hg.trans ((eq _ _ _).mpr (he.symm.trans ((eq _ _ _).mp hg))).symm
  have hs : Function.Surjective F := by
    intro v
    obtain ⟨u,d,hu,_,hd⟩ := determinantTheorem K n ⟨0,hn⟩
    let c (p : P) : UnitScalars K := ⟨v.val p,v.property.1 p⟩
    let r (p : P) := q (B.action.act p (d (c p)))
    have hr (p : P) : det (d (c p)) = v.val p := by
      rw [← hu,← hd,u.apply_symm_apply]
    have cr : Continuous r := continuous_quotient_mk'.comp (B.continuous_action.comp
      (continuous_id.prodMk (d.continuous.comp (v.val.continuous.subtype_mk _))))
    have same (p t : P) (h : B.proj p = B.proj t) : r p = r t := by
      obtain ⟨g,rfl⟩ := (API.uniqueAction B p t h).exists
      unfold r
      rw [B.action.act_mul,coset_eq,det_eq,det_mul,hr,hr,v.property.2]
    let s (x : X) := r (sec B x x)
    have se (x : X) (p : P) (h : B.proj p = x) : s x = r p :=
      same _ _ ((Construction.proj B x x).trans h.symm)
    have cs : Continuous s := by
      apply localCont
      intro x
      refine ⟨(chart B x).baseSet,(chart B x).isOpen_baseSet,mem B x,?_⟩
      exact (cr.comp (secCont B x _ continuous_subtype_val (fun y => y.property))).congr
        fun y => (se _ _ (Construction.proj B _ _)).symm
    let t : Sections B H := ⟨⟨s,cs⟩,fun x => (B.proj_act _ _).trans (Construction.proj B x x)⟩
    exact ⟨t,Subtype.ext (ContinuousMap.ext fun p =>
      ((eq t p (d (c p))).mp (se _ p rfl)).trans (hr p))⟩
  exact ⟨Equiv.ofBijective F ⟨hi,hs⟩,eq⟩

open Bundle
theorem metricsTheorem : metrics := by
  intro K X _ _ V B hb ha
  let H := isometryGroup K V.rank
  have good (m : V.Metric) : ∃ D : PrincipalBundle H X (OrthoFrame V m),
      Restricted B H {p | orthonormal V m p} D := by
    obtain ⟨D,h,k,_⟩ := (frameEquivalence K).2 V |>.2 m
    exact ⟨D,fun p => by rw [hb,h],fun p g => by rw [ha,k]; rfl⟩
  let F : V.Metric → Subbundles B H := fun m => ⟨_,good m⟩
  have base {Q : Set (Frame V)} {D : PrincipalBundle H X Q}
      (hD : Restricted B H Q D) (p : Q) : p.val.base = D.proj p := by
    rw [hD.1,hb]
  have atBase {Q : Set (Frame V)} {D : PrincipalBundle H X Q}
      (hD : Restricted B H Q D) (x : X) (p : Q) (h : D.proj p = x) :
      ∃ b : Std K V.rank ≃ₗ[K] V.E x, p.val = ⟨x,b⟩ := by
    subst x
    rw [← base hD p]
    exact ⟨p.val.iso,rfl⟩
  have hi : Function.Injective F := by
    intro m l he
    have inner : m.inner = l.inner := by
      funext x u v
      obtain ⟨D,hD⟩ := good m
      obtain ⟨p,hp⟩ := point D x
      obtain ⟨a,ea⟩ := atBase hD x p hp
      have hm : (⟨x,a⟩ : Frame V) ∈ (F m).val := ea ▸ p.property
      have hl := he ▸ hm
      obtain ⟨s,rfl⟩ := a.surjective u
      obtain ⟨t,rfl⟩ := a.surjective v
      exact (hm s t).trans (hl s t).symm
    cases m; cases l; congr
  have hs : Function.Surjective F := by
    rintro ⟨Q,D,hD⟩
    have ex (x : X) : ∃ b : Std K V.rank ≃ₗ[K] V.E x, (⟨x,b⟩ : Frame V) ∈ Q := by
      obtain ⟨p,hp⟩ := point D x
      obtain ⟨b,hb⟩ := atBase hD x p hp
      exact ⟨b,hb ▸ p.property⟩
    choose b h using ex
    let I (x : X) (u v : V.E x) := pairing ((b x).symm u) ((b x).symm v)
    have form (x : X) (a : Std K V.rank ≃ₗ[K] V.E x)
        (hq : (⟨x,a⟩ : Frame V) ∈ Q) (u v : V.E x) :
        I x u v = pairing (a.symm u) (a.symm v) := by
      let p : Q := ⟨⟨x,b x⟩,h x⟩
      let q : Q := ⟨⟨x,a⟩,hq⟩
      obtain ⟨g,hg⟩ := (API.uniqueAction D p q (by rw [← base hD,← base hD])).exists
      have e := hD.2 p g
      rw [hg,ha] at e
      have eg : a = g.val.trans (b x) := by
        change (⟨x,a⟩ : Frame V) = ⟨x,g.val.trans (b x)⟩ at e
        exact (Frame.mk.inj e).2 |> eq_of_heq
      obtain ⟨s,rfl⟩ := a.surjective u
      obtain ⟨t,rfl⟩ := a.surjective v
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,eg]; simp only [I,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
      exact g.property _ _
    have ci : Continuous (fun z : (V.sum V).Total => I z.1 z.2.1 z.2.2) := by
      let T := (V.sum V).Total
      have hd : Continuous (fun z : T => ((⟨z.1,z.2.1⟩ : V.Total),(⟨z.1,z.2.2⟩ : V.Total))) :=
        (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous
      have hp : Continuous (fun z : T => z.1) :=
        (FiberBundle.continuous_proj V.F V.E).comp hd.fst
      apply localCont
      intro z
      let U := {w : T | w.1 ∈ (chart D z.1).baseSet}
      refine ⟨U,(chart D z.1).isOpen_baseSet.preimage hp,mem D z.1,?_⟩
      let x (w : U) := w.val.1
      have cx : Continuous x := hp.comp continuous_subtype_val
      choose a ea using fun w : U => atBase hD (x w) _ (Construction.proj D z.1 (x w))
      have ca (v) : Continuous fun w => (⟨x w,a w v⟩ : V.Total) := by
        have c := continuous_subtype_val.comp (secCont D z.1 x cx (fun w => w.property))
        exact ((eval_cont V).comp (c.prodMk (continuous_const (y := v)))).congr
          fun w => by change eval (sec D z.1 (x w)).val v = _; rw [ea]; rfl
      exact (pairingCont (inverse_cont x cx a ca (fun w => w.val.2.1) (hd.fst.comp continuous_subtype_val))
        (inverse_cont x cx a ca (fun w => w.val.2.2) (hd.snd.comp continuous_subtype_val))).congr
          fun w => (form _ (a w) (by rw [← ea]; exact Subtype.property _) _ _).symm
    let m : V.Metric :=
      { inner := I
        symm := by intros; simp only [I,pairing,star_sum,star_mul,star_star]
        add := by intros; simp only [I,pairing,map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        smul := by
          intro x u c v
          simp only [I,pairing,map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        pos := fun x u hu => pairingPos _ ((map_ne_zero_iff _ (b x).symm.injective).mpr hu)
        continuous := ci }
    refine ⟨m,Subtype.ext ?_⟩
    ext p
    obtain ⟨x,a⟩ := p
    change (∀ u v, I x (a u) (a v) = pairing u v) ↔ (⟨x,a⟩ : Frame V) ∈ Q
    constructor
    · intro hm
      let g : H := ⟨a.trans (b x).symm,hm⟩
      let p : Q := ⟨⟨x,b x⟩,h x⟩
      have e := hD.2 p g
      rw [ha] at e
      have eq : right V p.val g.val = ⟨x,a⟩ := by
        apply frameEq
        intro v
        change (⟨x,b x ((b x).symm (a v))⟩ : V.Total) = ⟨x,a v⟩
        rw [LinearEquiv.apply_symm_apply]
      rw [← eq,← e]
      exact Subtype.property _
    · intro hq u v
      rw [form x a hq,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact ⟨Equiv.ofBijective F ⟨hi,hs⟩,fun _ _ => Iff.rfl⟩

def eu (K : Type) [RCLike K] (n : ℕ) : Std K n ≃L[K] EuclideanSpace K (Fin n) :=
  (PiLp.continuousLinearEquiv 2 K (fun _ : Fin n => K)).symm

lemma eu_inner (v w : Std K n) : inner K (eu K n v) (eu K n w) = pairing v w :=
  Finset.sum_congr rfl fun i _ => mul_comm (w i) (star (v i))

lemma extend (h : k ≤ n) (v : Stiefel K k n) :
    ∃ g : isometryGroup K n, ∀ i : Fin k, g.val (Pi.single (i.castLE h) 1) = v.val i := by
  let f : Fin k → Fin n := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective h
  let w := Function.extend f (eu K n ∘ v.val) 0
  have hw (i) : w (f i) = eu K n (v.val i) := hf.extend_apply _ _ _
  have ho : Orthonormal K ((Set.range f).domRestrict w) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simp only [Set.domRestrict_apply, hw, eu_inner,v.property,Subtype.mk.injEq,hf.eq_iff]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank K (EuclideanSpace K (Fin n)) = Fintype.card (Fin n)) ho
  let e := (eu K n).toLinearEquiv
  let a := (e.trans b.repr.symm.toLinearEquiv).trans e.symm
  have eq (x) : eu K n (a x) = b.repr.symm (eu K n x) := e.apply_symm_apply _
  refine ⟨⟨a,?_⟩,?_⟩
  · intro x y
    rw [← eu_inner,eq,eq,b.repr.symm.inner_map_map,eu_inner]
  · intro i
    apply (eu K n).injective
    rw [eq]
    change b.repr.symm (EuclideanSpace.single (f i) 1) = _
    rw [b.repr_symm_single,hb _ (Set.mem_range_self i),hw]

lemma compact_stiefel : CompactSpace (Stiefel K k n) := by
  let A := {v : Fin k → Std K n | ∀ i j, pairing (v i) (v j) = if i = j then 1 else 0}
  have cl : IsClosed A := by
    simp only [A,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (pairingCont (continuous_apply i) (continuous_apply j)) continuous_const
  let S := Metric.sphere (0 : EuclideanSpace K (Fin n)) 1
  have cs : IsCompact ((eu K n).symm '' S) :=
    (isCompact_sphere _ _).image (eu K n).symm.continuous
  apply (isCompact_iff_compactSpace (s := A)).mp
  apply (isCompact_univ_pi (fun _ : Fin k => cs)).of_isClosed_subset cl
  intro v hv i _
  refine ⟨eu K n (v i),?_,(eu K n).symm_apply_apply _⟩
  have ho : Orthonormal K (eu K n ∘ v) :=
    orthonormal_iff_ite.mpr fun i j => (eu_inner _ _).trans (hv i j)
  exact mem_sphere_zero_iff_norm.mpr (ho.1 i)

lemma single_pair (i j : Fin n) :
    pairing (𝕜 := K) (Pi.single i 1) (Pi.single j 1) = if i = j then 1 else 0 := by
  change star (Pi.single i 1 : Std K n) ⬝ᵥ (Pi.single j 1 : Std K n) = _
  simp [Pi.single_apply,eq_comm]

def columns (h : k ≤ n) (g : isometryGroup K n) : Stiefel K k n :=
  ⟨fun i => g.val (Pi.single (i.castLE h) 1),fun i j => by
    rw [g.property,single_pair]; simp only [(Fin.castLE_injective h).eq_iff]⟩

lemma compact_group : CompactSpace (isometryGroup K n) := by
  let h : n ≤ n := le_rfl
  choose f hf using extend (K := K) h
  have cf : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    change Continuous fun v => (f v).val (Pi.single j 1) i
    have e (v) : (f v).val (Pi.single j 1) = v.val j := hf v j
    simp_rw [e]
    exact (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  have sur : Function.Surjective f := by
    intro g
    refine ⟨columns h g,Subtype.ext ?_⟩
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun K (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]; exact hf (columns h g) i
  let := compact_stiefel (K := K) (n := n) (k := n)
  exact sur.compactSpace cf

theorem finiteFramesTheorem : finiteFrames := by
  intro K _ k n h
  let H := fixFirst K h
  have rel (g l : isometryGroup K n) :
      (QuotientGroup.mk g : isometryGroup K n ⧸ H) = QuotientGroup.mk l ↔
        columns h g = columns h l := by
    rw [QuotientGroup.eq]
    constructor
    · intro e
      apply Subtype.ext
      funext i
      exact (g.val.symm_apply_eq.mp (e i)).symm
    · intro e i
      exact g.val.symm_apply_eq.mpr (congrArg (fun a : Stiefel K k n => a.val i) e).symm
  let f : (isometryGroup K n ⧸ H) → Stiefel K k n :=
    Quotient.lift (columns h) (fun g l r => (rel g l).mp (Quotient.sound r))
  have hi : Function.Injective f := by
    intro a b
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨l,rfl⟩ := QuotientGroup.mk_surjective b
    exact (rel _ _).mpr
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨g,hg⟩ := extend h v
    exact ⟨QuotientGroup.mk g,Subtype.ext (funext hg)⟩
  have c : Continuous (columns (K := K) h) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => gl_eval continuous_subtype_val continuous_const
  let := compact_group (K := K) (n := n)
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have ce : Continuous e := c.quotient_lift _
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ _ => rfl⟩

open private localInverse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAssociated
variable {V : VBundle K X} {m : V.Metric}

def entry (t : Tuple V m k) (i : Fin k) : V.Total := ⟨t.x,t.v i⟩

lemma tuple_ext {s t : Tuple V m k} (e : s.x = t.x) (h : ∀ i, entry s i = entry t i) :
    s = t := by
  obtain ⟨x,v,hv⟩ := s
  obtain ⟨y,w,hw⟩ := t
  change x = y at e
  subst y
  have : v = w := funext fun i => TotalSpace.mk_inj.mp (h i)
  subst w
  rfl

lemma tuple_cont : Continuous (fun t : Tuple V m k => (t.x,entry t)) :=
  continuous_induced_dom

lemma tupleBundle (B : PrincipalBundle (isometryGroup K n) X P)
    (L : Link (isometryGroup K n).subtype B V (some m)) (h : k ≤ n) :
    ∃ e : Space B (fixFirst K h) ≃ₜ Tuple V m k,
      (∀ z, (e z).x = Reduction.proj B _ z) ∧ ∀ p i,
        entry (e (Quotient.mk _ p)) i = L.ev p (Pi.single (i.castLE h) 1) := by
  have rank := L.rank
  subst n
  let H := fixFirst K h
  let q := Quotient.mk (orbits B H)
  let u (i : Fin k) : Std K V.rank := Pi.single (i.castLE h) 1
  choose a ea ma using fun p => L.linear _ p rfl
  let F (p : P) : Tuple V m k :=
    ⟨B.proj p,fun i => a p (u i),fun i j => by
      refine (ma p _ _).trans ?_
      change pairing (u i) (u j) = _
      unfold u
      rw [single_pair]
      simp only [(Fin.castLE_injective h).eq_iff]⟩
  have ef (p i) : entry (F p) i = L.ev p (u i) := (ea p _).symm
  have cf : Continuous F := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk B.continuous_proj
    apply continuous_pi
    intro i
    exact (L.cont.comp (continuous_id.prodMk (continuous_const (y := u i)))).congr
      fun p => (ef _ _).symm
  have rel (p t : P) : q p = q t ↔ F p = F t := by
    constructor
    · intro e
      obtain ⟨g,rfl⟩ := Quotient.exact e
      apply tuple_ext (B.proj_act _ _).symm
      intro i
      rw [ef,ef,L.act]
      exact congrArg (L.ev p) (g.property i).symm
    · intro e
      have he : B.proj p = B.proj t := congrArg Tuple.x e
      obtain ⟨g,rfl⟩ := (API.uniqueAction B p t he).exists
      have hg : g ∈ H := by
        intro i
        have hi := congrArg (fun z => entry z i) e
        rw [ef,ef,L.act] at hi
        exact L.inj p hi.symm
      exact Quotient.sound (show (orbits B H).r _ _ from ⟨⟨g,hg⟩,rfl⟩)
  let f : Space B H → Tuple V m k :=
    Quotient.lift F (fun p t r => (rel p t).mp (Quotient.sound r))
  have hi : Function.Injective f := by
    intro z w
    obtain ⟨p,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨t,rfl⟩ := Quotient.mk_surjective w
    exact (rel _ _).mpr
  let := model_group (orthoModel K V.rank)
  obtain ⟨E,E₁,E₂⟩ := orbitChart B H
  obtain ⟨d,hd⟩ := finiteFramesTheorem K h
  have localInv (t : Tuple V m k) :
      ∃ U : Set (Tuple V m k), IsOpen U ∧ t ∈ U ∧
        ∃ s : C(U,Space B H), ∀ z : U, f (s z) = z.val := by
    let U := {z : Tuple V m k | z.x ∈ (chart B t.x).baseSet}
    have ct := tuple_cont (V := V) (m := m) (k := k)
    refine ⟨U,(chart B t.x).isOpen_baseSet.preimage ct.fst,mem B t.x,?_⟩
    let x (z : U) := z.val.x
    let p (z : U) := sec B t.x (x z)
    have cx : Continuous x := ct.fst.comp continuous_subtype_val
    have cp : Continuous p := secCont B t.x x cx (fun z => z.property)
    choose b eb mb using fun z : U => L.linear (x z) (p z) (Construction.proj B t.x _)
    have cb (v) : Continuous fun z => (⟨x z,b z v⟩ : V.Total) :=
      (L.cont.comp (cp.prodMk (continuous_const (y := v)))).congr (fun z => eb z v)
    let w (z : U) : Stiefel K k V.rank :=
      ⟨fun i => (b z).symm (z.val.v i),fun i j => by
        have e := mb z ((b z).symm (z.val.v i)) ((b z).symm (z.val.v j))
        rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at e
        exact e.symm.trans (z.val.ortho i j)⟩
    have cw : Continuous w := by
      apply Continuous.subtype_mk
      exact continuous_pi fun i => inverse_cont x cx b cb (fun z => z.val.v i)
        (((continuous_apply i).comp ct.snd).comp continuous_subtype_val)
    let s (z : U) := (E.symm (p z,d.symm (w z))).val.2
    have cs : Continuous s := (continuous_subtype_val.comp
      (E.symm.continuous.comp (cp.prodMk (d.symm.continuous.comp cw)))).snd
    refine ⟨⟨s,cs⟩,fun z => ?_⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (d.symm (w z))
    have es : s z = q (B.action.act (p z) g) := by
      have e := E₂ (p z) g
      have eq : E.symm (p z,d.symm (w z)) =
          ⟨(p z,q (B.action.act (p z) g)),(B.proj_act _ _).symm⟩ := by
        apply E.symm_apply_eq.mpr
        apply Prod.ext
        · symm; apply E₁
        · exact (e.trans hg).symm
      unfold s; rw [eq]
    change f (s z) = _
    rw [es]
    change F _ = _
    apply tuple_ext ((B.proj_act _ _).trans (Construction.proj B _ _))
    intro i
    have eq : g.val (u i) = (b z).symm (z.val.v i) :=
      (hd g i).symm.trans (congrArg (fun v : Stiefel K k V.rank => v.val i)
        ((congrArg d hg).trans (d.apply_symm_apply _)))
    rw [ef,L.act,eb]
    change (⟨x z,b z (g.val (u i))⟩ : V.Total) = _
    rw [eq,LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨e,he⟩ := localInverse f (cf.quotient_lift _) hi localInv
  refine ⟨e,fun z => ?_,fun p i => ?_⟩
  · obtain ⟨p,rfl⟩ := Quotient.mk_surjective z
    rw [he]; rfl
  · rw [he]; exact ef _ _

def asSphere (t : Tuple V m 1) : Sphere V m :=
  ⟨entry t 0,by
    change RCLike.re (m.inner t.x (t.v 0) (t.v 0)) = 1
    simp [t.ortho]⟩

def asTuple (t : Sphere V m) : Tuple V m 1 :=
  ⟨t.val.1,fun _ => t.val.2,by
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    have h : RCLike.re (m.inner t.val.1 t.val.2 t.val.2) = 1 := t.property
    have e := m.symm t.val.1 t.val.2 t.val.2
    rw [RCLike.star_def,RCLike.conj_eq_iff_re,h,RCLike.ofReal_one] at e
    exact e.symm⟩

theorem oneTuple : ∃ e : Tuple V m 1 ≃ₜ Sphere V m, ∀ t, (e t).val = entry t 0 := by
  have c : Continuous (asSphere (m := m)) := by
    apply continuous_induced_rng.mpr
    exact (continuous_apply (0 : Fin 1)).comp (tuple_cont (m := m)).snd
  have d : Continuous (asTuple (m := m)) := by
    apply continuous_induced_rng.mpr
    exact ((FiberBundle.continuous_proj V.F V.E).comp continuous_subtype_val).prodMk
      (continuous_pi fun _ => continuous_subtype_val)
  refine ⟨⟨⟨asSphere,asTuple,?_,fun _ => rfl⟩,c,d⟩,fun _ => rfl⟩
  intro t
  refine tuple_ext ?_ ?_
  · rfl
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rfl

theorem bundlesTheorem : bundles := by
  intro K X P _ _ _ n B V m L
  refine ⟨fun h => tupleBundle B L h,fun h => ?_⟩
  obtain ⟨e,_,he⟩ := tupleBundle B L h
  obtain ⟨d,hd⟩ := oneTuple (m := m)
  exact ⟨e.trans d,fun p => (hd _).trans (he p 0)⟩

theorem exteriorChartsTheorem : exteriorCharts := by
  have sign (z : ℝ) : star z * z = 1 ↔ z = 1 ∨ z = -1 := by
    rw [star_trivial,← pow_two,sq_eq_one_iff]
  refine ⟨?_,sign,?_⟩
  · intro K E _ _ _ n a
    let b := (Pi.basisFun K (Fin n)).map a
    let : FiniteDimensional K E := Module.Finite.of_basis b
    let f := exteriorPower.alternatingMapLinearEquiv b.det
    have sur : Function.Surjective f := by
      intro z
      refine ⟨z • exteriorPower.ιMulti K n b,?_⟩
      rw [map_smul]
      unfold f
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,b.det_self,smul_eq_mul,mul_one]
    have rank : Module.finrank K (⋀[K]^n E) = Module.finrank K K := by
      rw [exteriorPower.finrank_eq,Module.finrank_eq_card_basis b]
      simp
    let c := LinearEquiv.ofBijective f
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr sur,sur⟩
    have hc (v : Fin n → Std K n) : c (exteriorPower.ιMulti K n (a ∘ v)) = wedge v := by
      change exteriorPower.alternatingMapLinearEquiv b.det _ = _
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      unfold b
      rw [Module.Basis.det_map]
      have e : a.symm ∘ (a ∘ v) = v := funext fun _ => a.symm_apply_apply _
      rw [e]; rfl
    exact ⟨c,hc,fun g => (hc _).trans ((wedgesTheorem K n).2.1 g)⟩
  · intro n g
    have e : g ∈ special ℝ n ↔ det g = 1 := by
      change LinearEquiv.det g.val = 1 ↔ _
      exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
    rw [e]
    rcases (sign _).mp (det_unit g) with h|h <;> rw [h] <;> norm_num

end JointTopology.Bundles.Reductions
