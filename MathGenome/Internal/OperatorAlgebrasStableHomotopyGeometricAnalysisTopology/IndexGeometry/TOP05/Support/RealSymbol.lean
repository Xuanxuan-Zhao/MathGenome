import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_A2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealSymbol

noncomputable section
namespace IndexGeometry.TOP05.RealSymbol
open RealSpec RealGluingSpec BalancedSpec RealPencilSpec RealSymbolSpec
open scoped Quaternion ComplexConjugate OnePoint
universe u
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

private lemma adj (x : ℍ) (v w : Spinor) :
    pairing (create x v) w = pairing v (contract x w) := by
  simp [pairing, Fintype.sum_prod_type, create, contract, gradedSum,
    RealSymbolSpec.sign, coords]
  ring

private lemma square (x y : ℍ) (v : Spinor) :
    D x y (D x y v) = -((‖x‖^2 + ‖y‖^2 : ℝ) : ℂ) • v := by
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  funext ⟨i,j,k,h⟩
  cases i <;> cases j <;> cases k <;> cases h <;>
    simp [D, a, bOp, create, contract, gradedSum, RealSymbolSpec.sign, coords] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem algebra : algebraType := by
  refine ⟨adj,?_,fun x y v => ⟨square x y v,?_,?_,?_⟩⟩
  · intro v
    refine ⟨?_,?_,?_⟩ <;> funext ⟨i,j,k,h⟩ <;>
      cases i <;> cases j <;> cases k <;> cases h <;> norm_num [twist, κ, parity, degree]
  all_goals
    funext ⟨i,j,k,h⟩
    cases i <;> cases j <;> cases k <;> cases h <;>
      norm_num [D, a, bOp, κ, parity, twist, degree, lineProduct, z, create, contract,
        gradedSum, RealSymbolSpec.sign, coords] <;> ring

open RealGluing
open BottSpec (disk)
namespace Rotation
def t (x : S) : ℂ := ↑(max (1 - ‖coord x‖) 0)
def mat (x : S) : (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ where
  toFun v := (coord x * v.1 - t x * v.2, t x * v.1 + conj (coord x) * v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' k v := by ext <;> simp <;> ring

lemma bij (x : S) : Function.Bijective (mat x) := by
  have hn : coord x * conj (coord x) + t x ^ 2 ≠ 0 := by
    by_cases h : coord x = 0
    · simp [t,h]
    have hp := Complex.normSq_pos.mpr h
    rw [Complex.mul_conj,t,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg hp (sq_nonneg _)))
  have hi : Function.Injective (mat x) := by
    intro u v h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change coord x * u.1 - t x * u.2 = coord x * v.1 - t x * v.2 at h₁
    change t x * u.1 + conj (coord x) * u.2 = t x * v.1 + conj (coord x) * v.2 at h₂
    apply Prod.ext <;> apply mul_left_cancel₀ hn
    · linear_combination conj (coord x) * h₁ + t x * h₂
    · linear_combination coord x * h₂ - t x * h₁
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

lemma compat (x : S) (v : ℂ × ℂ) :
    mat (balancedSphere.action.act x) (conj v.1,conj v.2) =
      (conj (mat x v).1,conj (mat x v).2) := by
  have e : coord (balancedSphere.action.act x) = conj (coord x) := (weight_conj ∞ x).symm
  simp [mat,t,e]

lemma zero (x : S) (h : x ∈ disk true) : t x = 0 := by
  have he : 1 ≤ ‖coord x‖ := by
    rcases h with h|h
    · subst x
      change 1 ≤ ‖(1 : ℂ)‖
      simp
    cases x using OnePoint.rec with
    | infty => change 1 ≤ ‖(1 : ℂ)‖; simp
    | coe x => exact h
  simp [t,max_eq_right (sub_nonpos.mpr he)]

abbrev src := directSum (one balancedSphere.action) (one balancedSphere.action)
abbrev dst := directSum H (pull H rev)

lemma columns (j : S) (v : ℂ × ℂ) :
    ContinuousOn (fun x => dst.get j x (mat x v)) (dst.U j) := by
  change ContinuousOn (fun x => ((weight j x)⁻¹ * (mat x v).1,
    (weight (rev.f j) (rev.f x))⁻¹ * (mat x v).2))
      (domain j ∩ rev.f ⁻¹' domain (rev.f j))
  let U := domain j ∩ rev.f ⁻¹' domain (rev.f j)
  let f (x : S) := ((weight j x)⁻¹ * (mat x v).1,
    (weight (rev.f j) (rev.f x))⁻¹ * (mat x v).2)
  have piece (k : Bool) : ContinuousOn f (U ∩ disk k) := by
    let i : S := if k then ∞ else ↑(0 : ℂ)
    have hd (x : S) (h : x ∈ disk k) : x ∈ domain i := by
      cases k
      · exact h.1
      · exact FamilyLoops.Clutch.diskDomain true x h
    have hu := (RealSpec.transition i j).mono
      (show U ∩ disk k ⊆ domain i ∩ domain j from fun x h => ⟨hd x h.2,h.1.1⟩)
    have hv := (RealSpec.transition i (rev.f j)).comp
      (rev.f.continuous.continuousOn (s := U ∩ disk k))
      (fun x h => ⟨hd _ (((diskAction k).act ⟨x,h.2⟩).property),h.1.2⟩)
    cases k
    · have hc : ContinuousOn coord (U ∩ disk false) := by
        intro x h
        cases x using OnePoint.rec with
        | infty => exact (h.2.1 rfl).elim
        | coe z => exact ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.mpr continuousAt_id)
      have ht : ContinuousOn t (U ∩ disk false) :=
        Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const (c := (1 : ℝ))).sub hc.norm).sup (continuousOn_const (c := (0 : ℝ))))
      have h₁ := (hc.mul (continuousOn_const (c := v.1))).sub (ht.mul (continuousOn_const (c := v.2)))
      have h₂ := (ht.mul (continuousOn_const (c := v.1))).add (hc.star.mul (continuousOn_const (c := v.2)))
      apply ((hu.mul h₁).prodMk (hv.mul h₂)).congr
      intro x _
      have hw (y : S) : weight i y = 1 := rfl
      simp only [hw,mul_one]
      rfl
    · apply ((hu.mul (continuousOn_const (c := v.1))).prodMk
        (hv.mul (continuousOn_const (c := v.2)))).congr
      intro x hx
      have hw (y : S) : weight i y = coord y := rfl
      have e : coord (rev.f x) = conj (coord x) := (weight_conj ∞ x).symm
      simp [f,mat,zero x hx.2,hw,mul_assoc]
      change _ = ((weight (rev.f j) (rev.f x))⁻¹ * coord (rev.f x)) * v.2
      rw [e,mul_assoc]
  change ContinuousOn f U
  rw [continuousOn_iff_continuous_domRestrict]
  apply (FamilyLoops.byDisks (fun p : U => p.val) continuous_subtype_val _).mpr
  intro k
  exact (piece k).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
    (fun p => ⟨p.val.property,p.property⟩)

def trivialize : Morph src dst where
  m x := mat x
  real := compat
  cont _ j v := (columns j v).mono Set.inter_subset_right

end Rotation

theorem sign : signType := by
  constructor
  · intro w
    change (1 : ℂ)⁻¹ * ((w : ℂ) * 1) = _
    simp
  · have h := of_iso (isoOfBijective Rotation.trivialize Rotation.bij)
    change ofBundle _ (directSum (one _) (one _)) = ofBundle _ (directSum H (pull H rev)) at h
    rw [of_sum,of_sum] at h
    change _ = -(ofBundle _ H - ofBundle _ (one _))
    rw [neg_sub,sub_eq_iff_eq_add]
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)).trans (by abel)
open Topology Set JointGeometry.Spectra.Specs
structure Chart (P : Pointed.{u}) (X : Type u) [TopologicalSpace X] where
  f : X → P.base
  emb : IsOpenEmbedding f
  ne : ∀ x, f x ≠ P.base.point
  cover : ∀ p, p = P.base.point ∨ ∃ x, f x = p

section
variable {X : Type u} [TopologicalSpace X] {P : Pointed.{u}} (c : Chart P X)

def Chart.extended : OnePoint X → P.base := OnePoint.rec P.base.point c.f

def Chart.homeo [CompactSpace P.base] [T2Space P.base] : OnePoint X ≃ₜ P.base := by
  have bij : Function.Bijective c.extended := by
    constructor
    · intro x y
      induction x using OnePoint.rec <;> induction y using OnePoint.rec
      · exact fun _ => rfl
      · exact fun h => (c.ne _ h.symm).elim
      · exact fun h => (c.ne _ h).elim
      · exact fun h => congrArg (fun x : X => (x : OnePoint X)) (c.emb.injective h)
    · intro p
      rcases c.cover p with rfl | ⟨x,rfl⟩
      · exact ⟨∞,rfl⟩
      · exact ⟨↑x,rfl⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c.extended bij)
  change Continuous c.extended
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | coe x => exact OnePoint.continuousAt_coe.mpr c.emb.continuous.continuousAt
  | infty =>
    apply OnePoint.continuousAt_infty.mpr
    intro s hs
    obtain ⟨t,ht,ho,hp⟩ := mem_nhds_iff.mp hs
    refine ⟨c.f ⁻¹' tᶜ,ho.isClosed_compl.preimage c.emb.continuous,?_,
      fun x hx => ht (not_not.mp hx)⟩
    rw [c.emb.isEmbedding.isCompact_iff, image_preimage_eq_of_subset]
    · exact ho.isClosed_compl.isCompact
    · intro p h
      exact (c.cover p).resolve_left (fun e => h (e.symm ▸ (show P.base.point ∈ t from hp)))

def affine (t : Action X) : Chart (sphere t) X where
  f x := (x : OnePoint X)
  emb := OnePoint.isOpenEmbedding_coe
  ne := OnePoint.coe_ne_infty
  cover p := by
    change p = (∞ : OnePoint X) ∨ ∃ x : X, (x : OnePoint X) = p
    induction p using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe x => exact Or.inr ⟨x,rfl⟩

def away (Y : Pointed.{u}) [T2Space Y.base] :
    Chart Y {y : Y.base // y ≠ Y.base.point} where
  f := Subtype.val
  emb := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  ne x := x.property
  cover y := (eq_or_ne y _).imp_right fun h => ⟨⟨y,h⟩,rfl⟩
end

open RealGluing RealGluing.Sequence

def axes (P : Pointed.{u}) (Q : Pointed.{0}) : Set (P.base × Q.base) :=
  {v | v.1 = P.base.point ∨ v.2 = Q.base.point}

lemma smashHaus (P : Pointed.{u}) (Q : Pointed.{0}) [CompactSpace P.base]
    [CompactSpace Q.base] [T2Space P.base] [T2Space Q.base] :
    T2Space (smashSpace P Q).base :=
  Gluing.hausdorffQuot (A := axes P Q)
    ((isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd))

lemma smashCompact (P : Pointed.{u}) (Q : Pointed.{0}) [CompactSpace P.base]
    [CompactSpace Q.base] : CompactSpace (smashSpace P Q).base :=
  inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ axes P Q))))

lemma pt_zero (P : Pointed.{u}) (Q : Pointed.{0}) (x : P.base) (y : Q.base)
    (h : x = P.base.point ∨ y = Q.base.point) :
    pt P Q x y = (smashSpace P Q).base.point :=
  Quot.sound (r := collapseRel (· ∈ axes P Q)) (a := (x,y))
    (b := (P.base.point,Q.base.point)) ⟨h,Or.inl rfl⟩

def Chart.join {X : Type u} {Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {P : Pointed.{u}} {Q : Pointed.{0}} (c : Chart P X) (d : Chart Q Z) :
    Chart (smashSpace P Q) (X × Z) := by
  let q := Quot.mk (collapseRel (· ∈ axes P Q))
  let f := Prod.map c.f d.f
  have he := c.emb.prodMap d.emb
  have sep (x : X × Z) (p : P.base × Q.base) (h : q (f x) = q p) : f x = p :=
    (quot_sep (A := axes P Q) h).resolve_right fun e =>
      e.1.elim (c.ne x.1) (d.ne x.2)
  refine ⟨q ∘ f, .of_continuous_injective_isOpenMap (continuous_quot_mk.comp he.continuous)
    (fun x y h => he.injective (sep x _ h)) ?_,?_,?_⟩
  · intro s hs
    change IsOpen (q ⁻¹' ((q ∘ f) '' s))
    have h : q ⁻¹' ((q ∘ f) '' s) = f '' s := by
      ext p
      exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,sep x _ e⟩,fun ⟨x,hx,e⟩ => ⟨x,hx,congrArg q e⟩⟩
    rw [h]
    exact he.isOpenMap _ hs
  · exact fun x h => c.ne x.1 (congrArg Prod.fst (sep x (P.base.point,Q.base.point) h))
  · rintro ⟨x,y⟩
    rcases c.cover x with rfl | ⟨x,rfl⟩
    · exact Or.inl (pt_zero P Q _ _ (Or.inl rfl))
    rcases d.cover y with rfl | ⟨y,rfl⟩
    · exact Or.inl (pt_zero P Q _ _ (Or.inr rfl))
    exact Or.inr ⟨(x,y),rfl⟩

instance : CompactSpace A := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_sphere (0 : ℍ) 1
  simp only [Metric.sphere,dist_zero_right] at h
  exact h
instance : CompactSpace plus.base :=
  quotient_compact (t := antipodal) ⟨∅,isClosed_empty,fun _ h => h.elim⟩
instance : T2Space plus.base :=
  quotient_haus (t := antipodal) ⟨∅,isClosed_empty,fun _ h => h.elim⟩
instance : CompactSpace eight.base := inferInstanceAs (CompactSpace (OnePoint (ℍ × ℍ)))
instance : T2Space eight.base := inferInstanceAs (T2Space (OnePoint (ℍ × ℍ)))

def aChart : Chart plus A where
  f := (ins antipodal).f
  ne := ins_ne antipodal
  cover := quotient_cover (t := antipodal) ⟨∅,isClosed_empty,fun _ h => h.elim⟩
  emb := by
    let : T2Space (added antipodal).base := inferInstanceAs (T2Space plus.base)
    have h := (ins antipodal).f.continuous.isClosedEmbedding (ins_inj antipodal)
    refine ⟨h.isEmbedding,?_⟩
    have e : range (ins antipodal).f = {(plus.base.point)}ᶜ := by
      ext y
      refine ⟨fun ⟨x,hx⟩ => hx ▸ ins_ne antipodal x,fun hy => ?_⟩
      exact (quotient_cover (t := antipodal) ⟨∅,isClosed_empty,fun _ h => h.elim⟩ y).resolve_left hy
    erw [e]
    exact isClosed_singleton.isOpen_compl

def splitCoords : (ℍ × ℍ) ≃ₗ[ℝ] Four where
  toFun p := z p.1 p.2
  invFun w := (⟨w.1.re,w.2.1.re,w.2.2.1.re,w.2.2.2.re⟩,
               ⟨w.1.im,w.2.1.im,w.2.2.1.im,w.2.2.2.im⟩)
  left_inv p := by ext <;> simp [z,coords]
  right_inv w := by ext <;> simp [z,coords] <;> exact Complex.ext (by simp) (by simp)
  map_add' p q := by ext <;> simp [z,coords] <;> ring
  map_smul' c p := by ext <;> simp [z,coords] <;> ring

abbrev Chain (X : Type u) := (((X × ℂ) × ℂ) × ℂ) × ℂ
def regroup (X : Type u) [TopologicalSpace X] : (X × Four) ≃ₜ Chain X where
  toFun p := ((((p.1,p.2.1),p.2.2.1),p.2.2.2.1),p.2.2.2.2)
  invFun p := (p.1.1.1.1,p.1.1.1.2,p.1.1.2,p.1.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma unitSq (s : A) : Quaternion.normSq s.val = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self,s.property,one_mul]

def rotate (X : Type u) [TopologicalSpace X] :
    ((X × A) × ℍ × ℍ) ≃ₜ ((X × A) × ℍ × ℍ) where
  toFun p := (p.1,p.2.1,p.1.2.val * p.2.2)
  invFun p := (p.1,p.2.1,star p.1.2.val * p.2.2)
  left_inv p := by simp only [← mul_assoc,Quaternion.star_mul_self,unitSq,Quaternion.coe_one,one_mul]
  right_inv p := by simp only [← mul_assoc,Quaternion.self_mul_star,unitSq,Quaternion.coe_one,one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def changeCoords (X : Type u) [TopologicalSpace X] :
    ((X × A) × ℍ × ℍ) ≃ₜ Chain (X × A) :=
  ((rotate X).trans ((Homeomorph.refl _).prodCongr
    splitCoords.toContinuousLinearEquiv.toHomeomorph)).trans (regroup _)

def complexChart : Chart balancedSphere ℂ :=
  affine ⟨conj,Complex.continuous_conj,star_star⟩

def allPlanes {P : Pointed.{u}} {X : Type u} [TopologicalSpace X] (c : Chart P X) :
    Chart (fourth P) (Chain X) :=
  (((c.join complexChart).join complexChart).join complexChart).join complexChart

lemma conjugate_z (x y : ℍ) : z x (-y) = star (z x y) := by
  ext <;> simp [z,coords]

lemma identify {P Q : Pointed.{u}} [CompactSpace P.base] [T2Space P.base]
    [CompactSpace Q.base] [T2Space Q.base] {X Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Z] (c : Chart P X) (d : Chart Q Z) (g : X ≃ₜ Z) :
    ∃ h : P.base ≃ₜ Q.base, h P.base.point = Q.base.point ∧
      ∀ x, h (c.f x) = d.f (g x) := by
  let h := g.onePointCongr.trans d.homeo
  refine ⟨c.homeo.symm.trans h,?_,?_⟩
  · change h (c.homeo.symm (c.homeo ∞)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · intro x
    change h (c.homeo.symm (c.homeo (x : OnePoint X))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl

lemma fourZero (P : Pointed.{u}) (w : Four) :
    fourPt P P.base.point w = (fourth P).base.point := by
  apply pt_zero
  left
  apply pt_zero
  left
  apply pt_zero
  left
  exact pt_zero _ _ _ _ (Or.inl rfl)

lemma fourAct (P : Pointed.{u}) (x : P.base) (w : Four) :
    (fourth P).action.act (fourPt P x w) = fourPt P (P.action.act x) (star w) := rfl

abbrev origin (Y : Pointed.{u}) (u : Y.base) (s : A) :=
  pt Y plus u ((ins antipodal).f s)
abbrev input (Y : Pointed.{u}) (u : Y.base) (s : A) (x y : ℍ) :=
  pt (overA Y) eight (origin Y u s) (↑(x,y) : OnePoint (ℍ × ℍ))

lemma geometry (Y : Pointed.{u}) [T2Space Y.base]
    [CompactSpace (smashSpace (overA Y) eight).base]
    [T2Space (smashSpace (overA Y) eight).base]
    [CompactSpace (fourth (overA Y)).base] [T2Space (fourth (overA Y)).base] :
    ∃ i : Arrow (smashSpace (overA Y) eight) (fourth (overA Y)), Function.Bijective i.f ∧
      ∀ u s x y, i.f (input Y u s x y) = fourPt (overA Y) (origin Y u s) (z x (s.val * y)) := by
  let c := (away Y).join aChart
  let d : Chart (smashSpace (overA Y) eight) _ := c.join (affine (fixed (ℍ × ℍ)))
  obtain ⟨h,hp,he⟩ := identify (P := smashSpace (overA Y) eight) (Q := fourth (overA Y))
    d (allPlanes c) (changeCoords _)
  have formula (u : Y.base) (s : A) (x y : ℍ) :
      h (input Y u s x y) = fourPt (overA Y) (origin Y u s) (z x (s.val * y)) := by
    by_cases hu : u = Y.base.point
    · have t : origin Y u s = (overA Y).base.point := pt_zero _ _ _ _ (.inl hu)
      exact (congrArg h (pt_zero _ _ _ _ (.inl t))).trans (hp.trans
        ((fourZero _ _).symm.trans (congrArg (fun p => fourPt (overA Y) p _) t.symm)))
    exact he ((⟨u,hu⟩,s),x,y)
  refine ⟨⟨⟨⟨h,h.continuous⟩,?_⟩,hp⟩,h.bijective,formula⟩
  intro p
  change h ((smashSpace (overA Y) eight).action.act p) = (fourth (overA Y)).action.act (h p)
  rcases d.cover p with e | ⟨⟨⟨u,s⟩,x,y⟩,e⟩
  · subst p
    rw [Pointed.fixed,hp,Pointed.fixed]
  · subst p
    have act : (smashSpace (overA Y) eight).action.act (input Y u.val s x y) =
        input Y (Y.action.act u.val) (antipodal.act s) x y :=
      congrArg (fun v => pt (overA Y) eight (pt Y plus (Y.action.act u.val) v)
        (↑(x,y) : OnePoint (ℍ × ℍ))) ((ins antipodal).eqv s).symm
    change h ((smashSpace (overA Y) eight).action.act (input Y u.val s x y)) =
      (fourth (overA Y)).action.act (h (input Y u.val s x y))
    rw [act]
    rw [formula,formula,fourAct]
    change fourPt _ _ (z x (-s.val * y)) = _
    rw [neg_mul,conjugate_z]
    exact congrArg (fun v => fourPt (overA Y) (pt Y plus (Y.action.act u.val) v)
      (star (z x (s.val * y)))) ((ins antipodal).eqv s)
section
variable {P Q : Pointed.{u}} [CompactSpace P.base] [T2Space P.base]
    [CompactSpace Q.base] [T2Space Q.base]

lemma cancel (i : Arrow P Q) (j : Arrow Q P) (h : ∀ x, j.f (i.f x) = x)
    {r : reduced Q →+ reduced P} {s : reduced P →+ reduced Q}
    (hr : Induces i r) (hs : Induces j s) (x : reduced P) : r (s x) = x := by
  let k : Map P.action P.action := ⟨ContinuousMap.id _,fun _ => rfl⟩
  apply Subtype.ext
  rw [induced_val hr,induced_val hs,pull_comp i.toMap j.toMap k h]
  obtain ⟨E,n,e⟩ := normal x.val
  rw [e,map_sub,pulls,pulls]
  rfl

lemma pullEquiv (i : Arrow P Q) (hi : Function.Bijective i.f) :
    ∃ e : reduced Q ≃+ reduced P, Induces i e.toAddMonoidHom := by
  let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective i.f hi) i.f.continuous
  let j : Arrow Q P := {
    f := ⟨h.symm,h.symm.continuous⟩
    eqv := fun x => by
      apply h.injective
      change h (h.symm (Q.action.act x)) = h (P.action.act (h.symm x))
      rw [Homeomorph.apply_symm_apply]
      exact ((congrArg Q.action.act (h.apply_symm_apply x)).symm.trans (i.eqv _).symm)
    pt := h.injective ((h.apply_symm_apply _).trans i.pt.symm) }
  obtain ⟨r,hr⟩ := induces i
  obtain ⟨s,hs⟩ := induces j
  have a := cancel i j h.symm_apply_apply hr hs
  have b := cancel j i h.apply_symm_apply hs hr
  exact ⟨AddEquiv.ofBijective r ⟨Function.LeftInverse.injective b,
    Function.RightInverse.surjective a⟩,hr⟩
end

def flip {P Q : Pointed.{u}} (e : reduced P ≃+ reduced Q) :=
  e.trans (AddEquiv.neg _)

lemma flipStep {P : Pointed.{u}} {e : reduced P ≃+ reduced (smash P)}
    (h : Step P b.val e) : Step P (-b.val) (flip e) := by
  obtain ⟨q,m,hq,hm,hi,he⟩ := h
  refine ⟨q,m,hq,hm,hi,fun x => ?_⟩
  change q (-(e x).val) = _
  rw [map_neg,he,map_neg]

lemma step (P : Pointed.{u}) [CompactSpace P.base] [T2Space P.base] :
    ∃ e, Step P b.val e := by
  obtain ⟨q,m,hq,hm,hi,e,he⟩ := Balanced.periodicity.1 P inferInstance inferInstance
  exact ⟨e,q,m,hq,hm,hi,he⟩

theorem power : powerType.{u} := by
  intro P _ _
  obtain ⟨a,ha⟩ := step P
  obtain ⟨c,hc⟩ := step (smash P)
  obtain ⟨d,hd⟩ := step (smash (smash P))
  obtain ⟨e,he⟩ := step (smash (smash (smash P)))
  refine ⟨_,⟨a,c,d,e,ha,hc,hd,he,rfl⟩,
    flip a,flip c,flip d,flip e,flipStep ha,flipStep hc,flipStep hd,flipStep he,?_⟩
  ext x
  simp [flip]

lemma represents (P : Pointed.{u}) (e : reduced P ≃+ reduced (fourth P))
    (h : Power P (-b.val) e) : Represents P e := by
  refine ⟨ContinuousMap.id _,fun _ => rfl,?_,?_,?_⟩
  · intro w v
    change (conj (w : ℂ))⁻¹ * (1 * v) = (w : ℂ) * v
    rw [← Circle.coe_inv_eq_conj,one_mul]
    simp
  · rw [sign.2]
    exact h
  · intro x y v hv
    rw [(algebra.2.2 x y v).2.2.2,hv]
    funext ⟨i,j,k,h⟩
    simp only [lineProduct,gradedSum,external,box,line,mul_assoc]
    rfl

theorem transport : transportType.{u} := by
  intro Y _ _
  let P := overA Y
  let : CompactSpace (overA Y).base := smashCompact Y plus
  let : T2Space (overA Y).base := smashHaus Y plus
  let : CompactSpace (smashSpace (overA Y) eight).base := smashCompact _ _
  let : T2Space (smashSpace (overA Y) eight).base := smashHaus _ _
  let : CompactSpace (fourth (overA Y)).base := by unfold fourth; infer_instance
  let : T2Space (fourth (overA Y)).base := by unfold fourth; infer_instance
  obtain ⟨i,hi,hf⟩ := geometry Y
  obtain ⟨r,hr⟩ := pullEquiv i hi
  obtain ⟨e,he,hn⟩ := power (overA Y) inferInstance inferInstance
  refine ⟨i,e,e.trans r,hi,he,represents _ _ hn,hf,?_⟩
  obtain ⟨p,hp,hr⟩ := hr
  refine ⟨p,hp,fun x => ?_⟩
  change (r (e (e.symm x))).val = _
  rw [AddEquiv.apply_symm_apply]
  exact hr x

namespace Compactification
open RealPencil
open scoped TensorProduct
abbrev O : S := ↑(0 : ℂ)
abbrev L := one balancedSphere.action
def back (x : S) := if ‖coord x‖ ≤ 1 then conj (coord x) else (coord x)⁻¹

lemma outside (x : S) (h : x ∈ disk true) : back x = (coord x)⁻¹ := by
  have he : 1 ≤ ‖coord x‖ := by
    cases x using OnePoint.rec with
    | infty => change 1 ≤ ‖(1 : ℂ)‖; simp
    | coe w => exact h.resolve_left (OnePoint.coe_ne_infty _)
  unfold back
  split
  · rename_i hl
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,le_antisymm hl he]
    norm_num
  · rfl

lemma glue {U : Set S} {f : S → ℂ}
    (h : ∀ k, ContinuousOn f (U ∩ disk k)) : ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (FamilyLoops.byDisks (fun p : U => p.val) continuous_subtype_val _).mpr
  intro k
  exact (h k).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
    (fun p => ⟨p.val.property,p.property⟩)

lemma innerCont : ContinuousOn coord (disk false) := by
  intro x h
  cases x using OnePoint.rec with
  | infty => exact (h.1 rfl).elim
  | coe z => exact ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.mpr continuousAt_id)

def rise : Morph L H where
  m x := LinearMap.mul ℂ ℂ (coord x)
  real x v := by
    change ℂ at v
    change coord (balancedSphere.action.act x) * conj (v : ℂ) = conj (coord x * v)
    rw [map_mul,show coord (balancedSphere.action.act x) = conj (coord x) from (weight_conj ∞ x).symm]
  cont i j v := by
    change ℂ at v
    change ContinuousOn (fun x => (weight j x)⁻¹ * (coord x * (v : ℂ))) (Set.univ ∩ domain j)
    apply glue
    intro k
    cases k
    · have ht := (RealSpec.transition O j).mono
        (show (Set.univ ∩ domain j) ∩ disk false ⊆ domain O ∩ domain j from
          fun x h => ⟨h.2.1,h.1.2⟩)
      apply (ht.mul ((innerCont.mono Set.inter_subset_right).mul
        (continuousOn_const (c := (v : ℂ))))).congr
      intro x _
      simp [show weight O x = 1 from rfl]
    · have ht := (RealSpec.transition ∞ j).mono
        (show (Set.univ ∩ domain j) ∩ disk true ⊆ domain ∞ ∩ domain j from
          fun x h => ⟨FamilyLoops.Clutch.diskDomain true x h.2,h.1.2⟩)
      apply (ht.mul (continuousOn_const (c := (v : ℂ)))).congr
      intro x _
      exact (mul_assoc _ _ _).symm

def fall : Morph H L where
  m x := LinearMap.mul ℂ ℂ (back x)
  real x v := by
    change ℂ at v
    have he : coord (balancedSphere.action.act x) = conj (coord x) := (weight_conj ∞ x).symm
    change back (balancedSphere.action.act x) * conj (v : ℂ) = conj (back x * v)
    by_cases h : ‖coord x‖ ≤ 1 <;> simp [back,he,h]
  cont i j v := by
    change ℂ at v
    change ContinuousOn (fun x => back x * (weight i x * (v : ℂ))) (domain i ∩ Set.univ)
    apply glue
    intro k
    cases k
    · have ht := (RealSpec.transition i O).mono
        (show (domain i ∩ Set.univ) ∩ disk false ⊆ domain i ∩ domain O from
          fun x h => ⟨h.1.1,h.2.1⟩)
      apply ((innerCont.star.mono Set.inter_subset_right).mul
        (ht.mul (continuousOn_const (c := (v : ℂ))))).congr
      intro x h
      have hn : ‖coord x‖ ≤ 1 := by
        cases x using OnePoint.rec with
        | infty => exact (h.2.1 rfl).elim
        | coe w => exact h.2.2
      simp [back,hn,show weight O x = 1 from rfl]
    · have ht := (RealSpec.transition i ∞).mono
        (show (domain i ∩ Set.univ) ∩ disk true ⊆ domain i ∩ domain ∞ from
          fun x h => ⟨h.1.1,FamilyLoops.Clutch.diskDomain true x h.2⟩)
      apply (ht.mul (continuousOn_const (c := (v : ℂ)))).congr
      intro x h
      dsimp only [Pi.mul_apply]
      rw [outside x h.2]
      exact (mul_assoc _ _ _).symm

variable {W : Type} [AddCommGroup W] [Module ℂ W]
structure PairOp (W : Type) [AddCommGroup W] [Module ℂ W] where
  u : W →ₗ[ℂ] W
  d : W →ₗ[ℂ] W

def single (s : S) : PairOp ℂ :=
  ⟨LinearMap.mul ℂ ℂ (coord s), LinearMap.mul ℂ ℂ (back s)⟩

def extendOp (a : PairOp W) (s : S) : PairOp (W × W) :=
  let l := LinearMap.fst ℂ W W
  let r := LinearMap.snd ℂ W W
  ⟨((a.u.comp l) - back s • r).prod (coord s • l + a.d.comp r),
   (a.d.comp l + back s • r).prod (a.u.comp r - coord s • l)⟩

lemma up (a : PairOp W) (s : S) (v : W × W) :
    (extendOp a s).u v = (a.u v.1 - back s • v.2, coord s • v.1 + a.d v.2) := rfl
lemma down (a : PairOp W) (s : S) (v : W × W) :
    (extendOp a s).d v = (a.d v.1 + back s • v.2, a.u v.2 - coord s • v.1) := rfl

def Positive (a : PairOp W) (p : Prop) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ (r = 0 → p) ∧ ∀ v,
    a.d (a.u v) = (r : ℂ) • v ∧ a.u (a.d v) = (r : ℂ) • v

lemma radius (s : S) : ∃ r : ℝ, 0 ≤ r ∧ (r = 0 → s = O) ∧
    coord s * back s = (r : ℂ) := by
  unfold back
  split
  · refine ⟨Complex.normSq (coord s),Complex.normSq_nonneg _,?_,Complex.mul_conj _⟩
    intro h
    have hz := Complex.normSq_eq_zero.mp h
    cases s using OnePoint.rec with
    | infty => exact (one_ne_zero hz).elim
    | coe w => exact congrArg (fun z : ℂ => (z : S)) hz
  · rename_i h
    have hn : coord s ≠ 0 := fun e => h (by simp [e])
    exact ⟨1,zero_le_one,fun he => (one_ne_zero he).elim,by simp [hn]⟩

lemma initialPos (s : S) : Positive (single s) (s = O) := by
  obtain ⟨r,hr,h0,e⟩ := radius s
  refine ⟨r,hr,h0,fun v => ?_⟩
  simp [single,← e,mul_comm,mul_left_comm,mul_assoc]

lemma nextPos {a : PairOp W} {p : Prop} (ha : Positive a p) (s : S) :
    Positive (extendOp a s) (p ∧ s = O) := by
  obtain ⟨r,hr,h0,h⟩ := ha
  obtain ⟨t,ht,ht0,e⟩ := radius s
  refine ⟨r+t,add_nonneg hr ht,fun hz => ⟨h0 (by linarith),ht0 (by linarith)⟩,fun v => ?_⟩
  constructor <;> apply Prod.ext <;>
    simp only [up,down,map_add,map_sub,map_smul,(h _).1,(h _).2,Complex.ofReal_add,
      ← e,Prod.smul_fst,Prod.smul_snd] <;> module

lemma invert {a : PairOp W} {p : Prop} (ha : Positive a p) (hp : ¬p) :
    Function.Bijective a.u := by
  obtain ⟨r,_,h0,h⟩ := ha
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt h0 hp)
  refine ⟨fun x y e => ?_,fun y => ⟨(r : ℂ)⁻¹ • a.d y,?_⟩⟩
  · exact smul_right_injective W hr (((h x).1.symm.trans (congrArg a.d e)).trans (h y).1)
  · rw [map_smul,(h y).2,inv_smul_smul₀ hr]

variable {X : Type} [TopologicalSpace X] {t : Action X} [Star W]
open Products
structure BasisAt (E : RealBundle t) (o : X) (U : Set X) (W : Type)
    [AddCommGroup W] [Module ℂ W] [Star W] where
  e : ∀ x, W ≃ₗ[ℂ] E.F x
  real : ∀ x v, E.lift x (e x v) = e (t.act x) (star v)
  mem : U ⊆ E.U o
  chart : ∀ x ∈ U, ∀ v, E.put o x (e o v) = e x v

variable {E F : RealBundle t} {o : X} {U : Set X}

def doubledFrame (e : BasisAt E o U W) (f : BasisAt F o U W) :
    BasisAt (directSum (Products.external E L) (Products.external F H))
      (o,O) (U ×ˢ {∞}ᶜ) (W × W) where
  e p := ((e.e p.1).trans (TensorProduct.rid ℂ (E.F p.1)).symm).prodCongr
    ((f.e p.1).trans (TensorProduct.rid ℂ (F.F p.1)).symm)
  real p v := by
    apply Prod.ext
    · change TensorProduct.map (E.lift p.1) conjugation
        (e.e p.1 v.1 ⊗ₜ[ℂ] (1 : ℂ)) = e.e (t.act p.1) (star v.1) ⊗ₜ[ℂ] (1 : ℂ)
      rw [TensorProduct.map_tmul,e.real]
      exact congrArg (fun c : ℂ => _ ⊗ₜ[ℂ] c) (map_one (starRingEnd ℂ))
    · change TensorProduct.map (F.lift p.1) conjugation
        (f.e p.1 v.2 ⊗ₜ[ℂ] (1 : ℂ)) = f.e (t.act p.1) (star v.2) ⊗ₜ[ℂ] (1 : ℂ)
      rw [TensorProduct.map_tmul,f.real]
      exact congrArg (fun c : ℂ => _ ⊗ₜ[ℂ] c) (map_one (starRingEnd ℂ))
  mem := fun _ h => ⟨⟨e.mem h.1,trivial⟩,f.mem h.1,h.2⟩
  chart p hp v := by
    apply Prod.ext
    · change TensorProduct.map (E.put o p.1) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (e.e o v.1 ⊗ₜ[ℂ] (1 : ℂ)) = e.e p.1 v.1 ⊗ₜ[ℂ] (1 : ℂ)
      rw [TensorProduct.map_tmul,e.chart _ hp.1]
      rfl
    · change TensorProduct.map (F.put o p.1) (LinearMap.mul ℂ ℂ 1)
        (f.e o v.2 ⊗ₜ[ℂ] (1 : ℂ)) = f.e p.1 v.2 ⊗ₜ[ℂ] (1 : ℂ)
      rw [TensorProduct.map_tmul,f.chart _ hp.1]
      simp

def Modelled (t : Action X) (o : X) (U : Set X) (a : X → PairOp W) (k : KR0 t) : Prop :=
  ∃ (E F : RealBundle t) (m : Morph E F) (n : Morph F E)
    (e : BasisAt E o U W) (f : BasisAt F o U W),
    ofBundle _ E - ofBundle _ F = k ∧
    (∀ x v, m.m x (e.e x v) = f.e x ((a x).u v)) ∧
    (∀ x v, n.m x (f.e x v) = e.e x ((a x).d v))

def nextOp (a : X → PairOp W) (p : X × S) := extendOp (a p.1) p.2

abbrev joinedBundle (E F : RealBundle t) :=
  directSum (Products.external E L) (Products.external F H)

def nextUp (m : Morph E F) (n : Morph F E) :
    Morph (joinedBundle E F) (joinedBundle F E) :=
  Ops.pair
    (Ops.sub (Ops.comp (tensorMap m (Ops.ident L)) (Ops.fst _ _))
      (Ops.comp (tensorMap (Ops.ident F) fall) (Ops.snd _ _)))
    (Ops.add (Ops.comp (tensorMap (Ops.ident E) rise) (Ops.fst _ _))
      (Ops.comp (tensorMap n (Ops.ident H)) (Ops.snd _ _)))

def nextDown (m : Morph E F) (n : Morph F E) :
    Morph (joinedBundle F E) (joinedBundle E F) :=
  Ops.pair
    (Ops.add (Ops.comp (tensorMap n (Ops.ident L)) (Ops.fst _ _))
      (Ops.comp (tensorMap (Ops.ident E) fall) (Ops.snd _ _)))
    (Ops.sub (Ops.comp (tensorMap m (Ops.ident H)) (Ops.snd _ _))
      (Ops.comp (tensorMap (Ops.ident F) rise) (Ops.fst _ _)))

lemma mulTensor {B : Model} (v : B) (c : ℂ) :
    TensorProduct.map (LinearMap.id : B →ₗ[ℂ] B) (LinearMap.mul ℂ ℂ c)
      (v ⊗ₜ[ℂ] (1 : ℂ)) = (c • v) ⊗ₜ[ℂ] (1 : ℂ) := by
  simp [TensorProduct.smul_tmul]

lemma liftUp (m : Morph E F) (n : Morph F E) (e : BasisAt E o U W)
    (f : BasisAt F o U W) (a : X → PairOp W)
    (hu : ∀ x v, m.m x (e.e x v) = f.e x ((a x).u v))
    (hd : ∀ x v, n.m x (f.e x v) = e.e x ((a x).d v))
    (p : X × S) (v : W × W) :
    (nextUp m n).m p ((doubledFrame e f).e p v) =
      (doubledFrame f e).e p ((nextOp a p).u v) := by
  apply Prod.ext
  · change TensorProduct.map (m.m p.1) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (e.e p.1 v.1 ⊗ₜ[ℂ] (1 : ℂ)) -
      TensorProduct.map (LinearMap.id : F.F p.1 →ₗ[ℂ] F.F p.1) (LinearMap.mul ℂ ℂ (back p.2))
        (f.e p.1 v.2 ⊗ₜ[ℂ] (1 : ℂ)) =
      f.e p.1 ((a p.1).u v.1 - back p.2 • v.2) ⊗ₜ[ℂ] (1 : ℂ)
    rw [mulTensor,TensorProduct.map_tmul,hu,map_sub,map_smul,TensorProduct.sub_tmul]
    rfl
  · change TensorProduct.map (LinearMap.id : E.F p.1 →ₗ[ℂ] E.F p.1) (LinearMap.mul ℂ ℂ (coord p.2))
        (e.e p.1 v.1 ⊗ₜ[ℂ] (1 : ℂ)) +
      TensorProduct.map (n.m p.1) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (f.e p.1 v.2 ⊗ₜ[ℂ] (1 : ℂ)) =
      e.e p.1 (coord p.2 • v.1 + (a p.1).d v.2) ⊗ₜ[ℂ] (1 : ℂ)
    rw [mulTensor,TensorProduct.map_tmul,hd,map_add,map_smul,TensorProduct.add_tmul]
    rfl

lemma liftDown (m : Morph E F) (n : Morph F E) (e : BasisAt E o U W)
    (f : BasisAt F o U W) (a : X → PairOp W)
    (hu : ∀ x v, m.m x (e.e x v) = f.e x ((a x).u v))
    (hd : ∀ x v, n.m x (f.e x v) = e.e x ((a x).d v))
    (p : X × S) (v : W × W) :
    (nextDown m n).m p ((doubledFrame f e).e p v) =
      (doubledFrame e f).e p ((nextOp a p).d v) := by
  apply Prod.ext
  · change TensorProduct.map (n.m p.1) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (f.e p.1 v.1 ⊗ₜ[ℂ] (1 : ℂ)) +
      TensorProduct.map (LinearMap.id : E.F p.1 →ₗ[ℂ] E.F p.1) (LinearMap.mul ℂ ℂ (back p.2))
        (e.e p.1 v.2 ⊗ₜ[ℂ] (1 : ℂ)) =
      e.e p.1 ((a p.1).d v.1 + back p.2 • v.2) ⊗ₜ[ℂ] (1 : ℂ)
    rw [mulTensor,TensorProduct.map_tmul,hd,map_add,map_smul,TensorProduct.add_tmul]
    rfl
  · change TensorProduct.map (m.m p.1) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (e.e p.1 v.2 ⊗ₜ[ℂ] (1 : ℂ)) -
      TensorProduct.map (LinearMap.id : F.F p.1 →ₗ[ℂ] F.F p.1) (LinearMap.mul ℂ ℂ (coord p.2))
        (f.e p.1 v.1 ⊗ₜ[ℂ] (1 : ℂ)) =
      f.e p.1 ((a p.1).u v.2 - coord p.2 • v.1) ⊗ₜ[ℂ] (1 : ℂ)
    rw [mulTensor,TensorProduct.map_tmul,hu,map_sub,map_smul,TensorProduct.sub_tmul]
    rfl

def fourOp := nextOp (nextOp (nextOp single))

lemma fourBij (p : Cube) (hp : p ≠ RealSymbolSpec.center) : Function.Bijective (fourOp p).u := by
  apply invert (nextPos (nextPos (nextPos (initialPos p.1.1.1) p.1.1.2) p.1.2) p.2)
  rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
  exact hp (Prod.ext (Prod.ext (Prod.ext a b) c) d)

lemma back_inner (w : ℂ) (hw : ‖w‖ ≤ 1) : back (↑w) = conj w :=
  ite_eq_left hw

lemma fourFormula (w : Four) (hw : ‖w‖ ≤ 1) (v : Spinor) :
    (fourOp (finitePt w)).u (readBlock false v) = readBlock true (lineProduct w v) := by
  simp only [Prod.norm_def,max_le_iff] at hw
  simp only [fourOp,nextOp,finitePt,up,down,readBlock,
    lineProduct,gradedSum,single,
    back_inner _ hw.1,back_inner _ hw.2.1,back_inner _ hw.2.2.1,back_inner _ hw.2.2.2,
    show ∀ w : ℂ, coord (↑w) = w from fun _ => rfl]
  apply Prod.ext <;> apply Prod.ext <;> apply Prod.ext <;> simp [RealSymbolSpec.sign] <;> ring

lemma initial : Modelled balancedSphere.action O {∞}ᶜ single (-b.val) := by
  let e : BasisAt L O {∞}ᶜ ℂ :=
    ⟨fun _ => LinearEquiv.refl _ _,fun _ _ => rfl,Set.subset_univ _,fun _ _ _ => rfl⟩
  let f : BasisAt H O {∞}ᶜ ℂ :=
    ⟨fun _ => LinearEquiv.refl _ _,fun _ _ => rfl,fun _ h => h,fun _ _ v => one_mul v⟩
  refine ⟨L,H,rise,fall,e,f,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  exact (neg_sub (ofBundle _ H) (ofBundle _ L)).symm

lemma nextModel {a : X → PairOp W} {k : KR0 t}
    (h : Modelled t o U a k) :
    Modelled (prod t) (o,O) (U ×ˢ {∞}ᶜ) (nextOp a) (exterior t k (-b.val)) := by
  obtain ⟨E,F,m,n,e,f,rfl,hu,hd⟩ := h
  refine ⟨_,_,nextUp m n,nextDown m n,doubledFrame e f,doubledFrame f e,?_,
    liftUp m n e f a hu hd,liftDown m n e f a hu hd⟩
  change ofBundle _ (directSum (exteriorBundle E L) (exteriorBundle F H)) -
    ofBundle _ (directSum (exteriorBundle F L) (exteriorBundle E H)) =
    exterior t (ofBundle _ E - ofBundle _ F) (-(ofBundle _ H - ofBundle _ L))
  simp only [of_sum,map_sub,AddMonoidHom.sub_apply,map_neg,exterior_of]
  abel

abbrev finiteCube : Set Cube := (({∞}ᶜ ×ˢ {∞}ᶜ) ×ˢ {∞}ᶜ) ×ˢ {∞}ᶜ
lemma finite_mem (w : Four) : finitePt w ∈ finiteCube :=
  ⟨⟨⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _⟩,
      OnePoint.coe_ne_infty _⟩,OnePoint.coe_ne_infty _⟩

local notation "C₀" => RealSymbolSpec.center

lemma local_frame {B : RealBundle cubeAction} (e : BasisAt B C₀ finiteCube V) :
    LocalFrame B (e.e C₀) := by
  refine ⟨fun v => ?_,fun w => e.mem (finite_mem w)⟩
  refine HEq.trans (heq_of_eq (e.real C₀ v)) ?_
  have hz : balancedSphere.action.act O = O :=
    congrArg (fun z : ℂ => (z : S)) (map_zero (starRingEnd ℂ))
  have he : cubeAction.act C₀ = C₀ := Prod.ext (Prod.ext (Prod.ext hz hz) hz) hz
  exact (show ∀ x y : Cube, x = y → HEq (e.e x (star v)) (e.e y (star v)) from
    fun _ _ h => by cases h; rfl) _ _ he

def cartClass := exterior (prod (prod balancedSphere.action))
  (exterior (prod balancedSphere.action) (exterior balancedSphere.action b.val b.val) b.val) b.val

lemma compactModel : Modelled cubeAction C₀ finiteCube fourOp cartClass := by
  have h := nextModel (nextModel (nextModel initial))
  simp only [map_neg,AddMonoidHom.neg_apply,neg_neg] at h
  exact h

lemma realize (c : reduced smashFour)
    (hi : Function.Injective (fun z : reduced smashFour => pullKR crushFour z.val))
    (hc : pullKR crushFour c.val = cartClass) : Clutched c := by
  obtain ⟨E,F,m,n,e,f,h,hu,_⟩ := compactModel
  refine ⟨_,E,F,m,e.e C₀,f.e C₀,pulls _,hi,hc.trans h.symm,
    local_frame e,local_frame f,?_,?_⟩
  · intro p hp
    have eq : m.m p ∘ e.e p = f.e p ∘ (fourOp p).u := funext (hu p)
    have hbij := (f.e p).bijective.comp (fourBij p hp)
    rw [← eq] at hbij
    exact ⟨fun x y hxy => by
      obtain ⟨a,rfl⟩ := (e.e p).surjective x
      obtain ⟨b,rfl⟩ := (e.e p).surjective y
      exact congrArg (e.e p) (hbij.injective hxy),
      fun y => by obtain ⟨a,ha⟩ := hbij.surjective y; exact ⟨e.e p a,ha⟩⟩
  · intro x y v hw hv
    dsimp only
    erw [e.chart _ (finite_mem _),f.chart _ (finite_mem _),hu,
      (algebra.2.2 x y v).2.2.2,hv,fourFormula _ hw]

/-- On small spaces Tensor gives a Box, so the product in Step is
the canonical bundle product. -/
lemma stepFormula (P : Pointed.{0}) {e : reduced P ≃+ reduced (smash P)}
    (h : Step P b.val e) (z : reduced P) :
    pullKR (collapseSphere P) (e z).val = exterior P.action z.val b.val := by
  obtain ⟨q,m,hq,hm,_,he⟩ := h
  have eq : q = pullKR (collapseSphere P) := by
    apply AddMonoidHom.ext
    apply onGenerators
    intro E
    rw [hq,pulls]
  rw [← eq,he]
  have em : m = exterior P.action := by
    apply AddMonoidHom.ext
    apply onGenerators
    intro E
    apply AddMonoidHom.ext
    apply onGenerators
    intro J
    obtain ⟨D,⟨l,hr,hc⟩,hD⟩ := hm E J
    exact hD.trans (exterior_box (show Box E J from ⟨D,l,hr,hc⟩)).symm
  rw [em]

variable {Y : Type} [TopologicalSpace Y] {s : Action Y}
def cross (g : Map t s) : Map (prod t) (prod s) :=
  ⟨⟨Prod.map g.f id,g.f.continuous.prodMap continuous_id⟩,
   fun p => Prod.ext (g.eqv p.1) rfl⟩

lemma natural (g : Map t s) (x : KR0 s) (J : RealBundle balancedSphere.action) :
    pullKR (cross g) (exterior s x (ofBundle _ J)) =
      exterior t (pullKR g x) (ofBundle _ J) := by
  refine onGenerators ((pullKR (cross g)).comp ((exterior s).flip (ofBundle _ J)))
    (((exterior t).flip (ofBundle _ J)).comp (pullKR g)) ?_ x
  intro D
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,exterior_of]
  rw [pulls,pulls,exterior_of]
  exact of_iso {
    e := fun _ => LinearEquiv.refl _ _
    intertwine := fun p v => Balanced.tensor_cast D J (g.f p.1) _ (g.eqv p.1) p.2 v
    continuous := (exteriorBundle (pull D g) J).changeChart
    inverse := (exteriorBundle (pull D g) J).changeChart }

lemma nextFormula (P : Pointed.{0}) [CompactSpace P.base] [T2Space P.base]
    {e : reduced P ≃+ reduced (smash P)} (h : Step P b.val e)
    (g : Map t P.action) (x : reduced P) :
    pullKR (nextCollapse P g) (e x).val = exterior t (pullKR g x.val) b.val := by
  rw [← pull_comp (cross g) (collapseSphere P) (nextCollapse P g) (fun _ => rfl),
    stepFormula P h]
  change pullKR _ (exterior _ _ (ofBundle _ H - ofBundle _ L)) =
    exterior _ _ (ofBundle _ H - ofBundle _ L)
  rw [map_sub,map_sub,natural,natural,map_sub]

lemma detect [CompactSpace X] [T2Space X] (P : Pointed.{0})
    [CompactSpace P.base] [T2Space P.base]
    {e : reduced P ≃+ reduced (smash P)} (h : Step P b.val e)
    (g : Map t P.action)
    (hi : Function.Injective (fun x : reduced P => pullKR g x.val)) :
    Function.Injective (fun x : reduced (smash P) => pullKR (nextCollapse P g) x.val) := by
  intro u v
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  dsimp only
  rw [nextFormula P h,nextFormula P h]
  intro he
  obtain ⟨d,hd,_⟩ := RealPencil.product t
  apply congrArg e
  apply hi
  have hh : d.symm (0,pullKR g x.val) = d.symm (0,pullKR g y.val) := by
    rw [hd,hd,he]
  exact congrArg Prod.snd (d.symm.injective hh)

end Compactification

open Compactification in
theorem descent : descentType := by
  let : CompactSpace balancedSphere.base := inferInstanceAs (CompactSpace S)
  let : T2Space balancedSphere.base := inferInstanceAs (T2Space S)
  obtain ⟨a,ha⟩ := step balancedSphere
  obtain ⟨d,hd⟩ := step (smash balancedSphere)
  obtain ⟨e,he⟩ := step (smash (smash balancedSphere))
  refine ⟨a,d,e,ha,hd,he,realize _ ?_ ?_⟩
  · exact detect _ he _ (detect _ hd _ (Balanced.pull_inj balancedSphere))
  · unfold crushFour
    rw [nextFormula _ he,nextFormula _ hd,stepFormula _ ha]
    rfl

end IndexGeometry.TOP05.RealSymbol
