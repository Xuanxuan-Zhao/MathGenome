import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.QuaternionLift

noncomputable section
namespace IndexGeometry.TOP05.QuaternionLift
open RealSymbolSpec RealSpec RealGluingSpec QuaternionLiftSpec
open scoped Quaternion ComplexConjugate
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

-- Real Clifford generators, with the common factor i removed.
def c (x : ℍ) := gradedSum (coords x) (coords x)
lemma b_eq (x : ℍ) (v : Spinor) : bOp x v = Complex.I • c x v := by
  funext ⟨i,j,k,l⟩
  simp [bOp,create,contract,c,gradedSum,ite_mul]
  split_ifs <;> ring
lemma c_scale (x : ℍ) (z : ℂ) (v : Spinor) : c x (z • v) = z • c x v := by
  funext ⟨i,j,k,l⟩
  simp [c,gradedSum]
  ring

def W (v : Spinor) : Spinor := fun (i,j,k,l) =>
  RealSymbolSpec.sign i * RealSymbolSpec.sign k * v (!i,!j,!k,!l)

lemma volume (v : Spinor) : vol v = W v := by
  unfold vol
  simp only [b_eq,c_scale,smul_smul,Complex.I_mul_I]
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [c,gradedSum,coords,W,RealSymbolSpec.sign]

def G (x : ℍ) (v : Spinor) := c x (c 1 v)
/-- The two quaternion actions on the negative and positive volume
eigenspaces, respectively. The corresponding rotation is y ↦ p y q*. -/
def R (p q : ℍ) (v : Spinor) :=
  (2 : ℂ)⁻¹ • (G p (v - W v) + G (star q) (v + W v))

lemma step (x p q : ℍ) (v : Spinor) :
    G x (R p q v) = R (x*p) (star x*q) v := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [R,G,c,gradedSum,coords,W,RealSymbolSpec.sign] <;> ring

lemma flip (p q : ℍ) (v : Spinor) :
    c 1 (R p q v) = R q p (c 1 v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [R,G,c,gradedSum,coords,W,RealSymbolSpec.sign] <;> ring

lemma rightStep (x p q : ℍ) (v : Spinor) :
    R p q (G x v) = R (p*x) (q*star x) v := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [R,G,c,gradedSum,coords,W,RealSymbolSpec.sign] <;> ring

lemma one_c (v : Spinor) : c 1 (c 1 v) = v := by
  funext ⟨i,j,k,l⟩
  simp [c,coords,gradedSum]

lemma base (v : Spinor) : R 1 1 v = v := by
  simp only [R,star_one,G,one_c]
  module

lemma c_step (x p q : ℍ) (v : Spinor) :
    c x (R p q v) = R (x*q) (star x*p) (c 1 v) := by
  rw [← step,← flip,G,one_c]

lemma r_step (x p q : ℍ) (v : Spinor) :
    R p q (c x v) = R (p*x) (q*star x) (c 1 v) := by
  rw [← rightStep,G,one_c]

lemma unitL (x : A) : star x.val * x.val = 1 := by
  rw [Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,x.property]
  simp
lemma unitR (x : A) : x.val * star x.val = 1 := by
  rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,x.property]
  simp
def rot (p q : ℍ) (y : ℍ) := p*y*star q
lemma intertwine (p q : A) (y : ℍ) (v : Spinor) :
    R p.val q.val (c y v) = c (rot p.val q.val y) (R p.val q.val v) := by
  rw [r_step,c_step]
  simp only [rot,star_mul,star_star,mul_assoc,unitL,mul_one]

lemma R_neg (p q : ℍ) : R (-p) (-q) = - R p q := by
  funext v
  have h (x : ℍ) (w : Spinor) : G (-x) w = -G x w := by
    funext ⟨i,j,k,l⟩
    simp [G,c,gradedSum,coords]
    ring
  simp [R,h,neg_add_rev,add_comm]

lemma pair_step (x y p q : ℍ) :
    bOp x ∘ bOp y ∘ R p q = R (-(x*(star y*p))) (-(star x*(y*q))) := by
  rw [R_neg]
  funext v
  simp only [Function.comp_apply,b_eq,c_scale,c_step,one_c,smul_smul,Complex.I_mul_I,
    neg_one_smul,Pi.neg_apply]

lemma refl_step (x y : A) (p q : ℍ) :
    QuaternionLiftSpec.refl x ∘ QuaternionLiftSpec.refl y ∘ rot p q =
      rot (-(x.val*(star y.val*p))) (-(star x.val*(y.val*q))) := by
  funext v
  simp [QuaternionLiftSpec.refl,rot,mul_assoc]

def Good (p q : ℍ) := EvenWord (fun x => bOp x.val) (R p q) ∧
  EvenWord QuaternionLiftSpec.refl (rot p q)

lemma start : Good 1 1 := by
  unfold Good
  rw [show R 1 1 = id from funext base,show rot 1 1 = id by funext v; simp [rot]]
  exact ⟨.nil,.nil⟩

lemma advance {p q x : ℍ} (hx : ‖x‖ = 1) (h : Good p q) : Good (x*p) (star x*q) := by
  let u : A := ⟨x,hx⟩
  let v : A := ⟨-1,by simp⟩
  have a := EvenWord.pair u v h.1
  have b := EvenWord.pair u v h.2
  rw [pair_step] at a
  rw [refl_step] at b
  simpa [u,v,Good] using And.intro a b

open NormedSpace in
lemma half (s : A) : ∃ a : A, a.val*a.val = s.val := by
  by_cases h : 1 + s.val = 0
  · have hs := eq_neg_of_add_eq_zero_right h
    refine ⟨⟨⟨0,1,0,0⟩,?_⟩,?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [sq,← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      norm_num
    · rw [hs]
      ext <;> norm_num
  let a : A := ⟨‖1+s.val‖⁻¹ • (1+s.val),by rw [norm_smul]; simp [h]⟩
  have ha : a.val = s.val * star a.val := by
    simp [a,mul_add,unitR,add_comm]
  exact ⟨a,by conv => lhs; lhs; rw [ha]
              rw [mul_assoc,unitL,mul_one]⟩

open NormedSpace in
lemma perp (a : A) : ∃ b : A, b.val * star a.val = a.val * b.val := by
  suffices ∃ b : ℍ, b ≠ 0 ∧ b * star a.val = a.val * b by
    obtain ⟨b,h,e⟩ := this
    exact ⟨⟨‖b‖⁻¹ • b,by rw [norm_smul]; simp [h]⟩,by
      simp only [smul_mul_assoc,mul_smul_comm,e]⟩
  by_cases h : a.val.imI = 0
  · exact ⟨⟨0,1,0,0⟩,by intro e; simpa using congrArg (fun x : ℍ => x.imI) e,by
      ext <;> simp [h]⟩
  exact ⟨⟨0,-a.val.imJ,a.val.imI,0⟩,by intro e; apply h; exact congrArg (fun x : ℍ => x.imJ) e,by
    ext <;> simp <;> ring⟩

/-- A square root a of p q and a perpendicular unit b give
a b a* b* = p q. Three applications of G thus produce (p q,1),
which acts on (q*,q) to give the desired pair. -/
lemma good (p q : A) : Good p.val q.val := by
  obtain ⟨a,ha⟩ := half ⟨p.val*q.val, by rw [norm_mul,p.property,q.property,one_mul]⟩
  obtain ⟨b,hb⟩ := perp a
  have t : Good (star q.val) q.val := by
    simpa using advance (x := star q.val) (by simp [q.property]) start
  have g := advance a.property (advance b.property (advance
    (x := star a.val * star b.val) (by simp [norm_mul,a.property,b.property]) t))
  change a.val * a.val = p.val * q.val at ha
  simp only [star_mul,star_star,mul_assoc] at g
  rw [← mul_assoc b.val,hb,mul_assoc a.val b.val,← mul_assoc b.val,unitR,one_mul,
    ← mul_assoc,ha,mul_assoc,unitR,mul_one,← mul_assoc (star b.val),unitL,one_mul,
    ← mul_assoc,unitL,one_mul] at g
  exact g

abbrev Pair := A × A
def spin (t : Pair) : Spin := ⟨_,(good t.1 t.2).1⟩
def turn (t : Pair) : Rot := ⟨_,(good t.1 t.2).2⟩
def o : A := ⟨1,norm_one⟩
def nextPair (x y : A) (t : Pair) : Pair :=
  (⟨-(x.val*(star y.val*t.1.val)),by simp [norm_mul,x.property,y.property,t.1.property]⟩,
   ⟨-(star x.val*(y.val*t.2.val)),by simp [norm_mul,x.property,y.property,t.2.property]⟩)

lemma spin_onto : Function.Surjective spin := by
  rintro ⟨f,h⟩
  induction h with
  | nil => exact ⟨(o,o),Subtype.ext (funext base)⟩
  | pair x y h ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨nextPair x y t,Subtype.ext ((pair_step _ _ _ _).symm.trans
      (congrArg (fun g => bOp x.val ∘ bOp y.val ∘ g) (congrArg Subtype.val e)))⟩

lemma turn_onto : Function.Surjective turn := by
  rintro ⟨f,h⟩
  induction h with
  | nil => exact ⟨(o,o),Subtype.ext (show rot 1 1 = id by funext v; simp [rot])⟩
  | pair x y h ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨nextPair x y t,Subtype.ext ((refl_step x y _ _).symm.trans
      (congrArg (fun g => QuaternionLiftSpec.refl x ∘ QuaternionLiftSpec.refl y ∘ g)
        (congrArg Subtype.val e)))⟩

-- The eight even vacuum coordinates recover the eight real parameters.
lemma spin_inj : Function.Injective spin := by
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
  have e : R p q = R x y := congrArg Subtype.val h
  let v : Spinor := fun m => if m = (false,false,false,false) then 1 else 0
  have a := congrFun (congrFun e v) (false,false,false,false)
  have b := congrFun (congrFun e v) (true,true,true,true)
  have d := congrFun (congrFun e v) (true,true,false,false)
  have f := congrFun (congrFun e v) (false,false,true,true)
  have g := congrFun (congrFun e v) (true,false,true,false)
  have j := congrFun (congrFun e v) (false,true,false,true)
  have k := congrFun (congrFun e v) (true,false,false,true)
  have l := congrFun (congrFun e v) (false,true,true,false)
  norm_num [R,G,c,coords,gradedSum,W,v,RealSymbolSpec.sign] at a b d f g j k l
  apply Prod.ext <;> apply Subtype.ext <;> ext <;> dsimp <;> apply Complex.ofReal_injective <;> grind

lemma turn_fiber (t u : Pair) (h : turn t = turn u) :
    u = t ∨ u = (antipodal.act t.1,antipodal.act t.2) := by
  have e (y : ℍ) : t.1.val*y*star t.2.val = u.1.val*y*star u.2.val :=
    congrFun (congrArg Subtype.val h) y
  let z := star u.1.val * t.1.val
  have a (y : ℍ) : z*y = y*(star u.2.val*t.2.val) := by
    have r := congrArg (fun w => star u.1.val * w * t.2.val) (e y)
    simp only [mul_assoc,unitL,mul_one] at r
    rw [← mul_assoc (star u.1.val) u.1.val,unitL,one_mul] at r
    simpa [z,mul_assoc] using r
  have ez : z = star u.2.val*t.2.val := by simpa using a 1
  have m (y : ℍ) : z*y = y*z := by rw [a,← ez]
  have i := m ⟨0,1,0,0⟩
  have j := m ⟨0,0,1,0⟩
  have st : star z = z := by
    rw [Quaternion.ext_iff] at i j ⊢
    simp at i j ⊢
    grind
  have sq : z*z = 1 := by
    nth_rw 1 [← st]
    exact unitL ⟨z,by simp [z,norm_mul,u.1.property,t.1.property]⟩
  have e1 : u.1.val*z = t.1.val := by unfold z; rw [← mul_assoc,unitR,one_mul]
  have e2 : u.2.val*z = t.2.val := by rw [ez,← mul_assoc,unitR,one_mul]
  rcases mul_eq_zero.mp (show (z-1)*(z+1) = 0 by
    rw [mul_add,sub_mul,mul_one,one_mul,sq]; abel) with h|h
  · simp [sub_eq_zero.mp h] at e1 e2
    exact .inl (Prod.ext (Subtype.ext e1) (Subtype.ext e2))
  · simp [eq_neg_of_add_eq_zero_left h] at e1 e2
    exact .inr (Prod.ext (Subtype.ext (by change u.1.val = -t.1.val; rw [← e1,neg_neg])) (Subtype.ext (by change u.2.val = -t.2.val; rw [← e2,neg_neg])))


attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI Quaternion.continuous_imJ Quaternion.continuous_imK
lemma cont_R : Continuous (fun z : (ℍ × ℍ) × Spinor => R z.1.1 z.1.2 z.2) := by
  have hc : Continuous (fun z : ℍ × Spinor => c z.1 z.2) := by
    apply continuous_pi
    rintro ⟨i,j,k,l⟩
    simp only [c,gradedSum,coords,ite_self]
    fun_prop
  have hw : Continuous W := by
    apply continuous_pi
    rintro ⟨i,j,k,l⟩
    simp only [W]
    fun_prop
  have hg : Continuous (fun z : ℍ × Spinor => G z.1 z.2) :=
    hc.comp (continuous_fst.prodMk (hc.comp (continuous_const.prodMk continuous_snd)))
  unfold R
  exact (continuous_const (y := (2 : ℂ)⁻¹)).smul ((hg.comp ((continuous_fst.fst).prodMk
    (continuous_snd.sub (hw.comp continuous_snd)))).add
    (hg.comp (continuous_fst.snd.star.prodMk (continuous_snd.add (hw.comp continuous_snd)))))

lemma spin_cont : Continuous spin := by
  have h : Continuous (fun t : Pair => R t.1.val t.2.val) := by
    apply continuous_pi
    intro v
    have h₁ := cont_R.comp (show Continuous (fun t : Pair => ((t.1.val,t.2.val),v)) from ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const)
    exact h₁
  exact h.subtype_mk _
lemma turn_cont : Continuous turn := by
  have h : Continuous (fun t : Pair => rot t.1.val t.2.val) := by
    apply continuous_pi
    intro y
    unfold rot
    fun_prop
  exact h.subtype_mk _

open Topology
local instance compactA : CompactSpace A := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_sphere (0 : ℍ) 1
  simp only [Metric.sphere,dist_zero_right] at h
  exact h

def negP (t : Pair) := (antipodal.act t.1,antipodal.act t.2)
lemma negP_cont : Continuous negP :=
  (antipodal.cont.comp continuous_fst).prodMk (antipodal.cont.comp continuous_snd)
lemma negP_ne (t : Pair) : negP t ≠ t := by
  intro h
  have e : -t.1.val = t.1.val := congrArg (fun x : Pair => x.1.val) h
  have z : t.1.val = 0 := by
    rw [Quaternion.ext_iff] at e ⊢
    simp at e ⊢
    grind
  have a := t.1.property
  simp [z] at a
lemma negP_turn (t : Pair) : turn (negP t) = turn t := by
  apply Subtype.ext
  funext y
  change -t.1.val*y*star (-t.2.val) = t.1.val*y*star t.2.val
  simp
-- The quotient is open since saturation adds just the antipodal translate.
lemma turn_cover : IsCoveringMap turn := by
  have ho : IsOpenMap turn := by
    intro V hV
    apply (IsQuotientMap.of_surjective_continuous turn_onto turn_cont).isOpen_preimage.mp
    have e : turn ⁻¹' (turn '' V) = V ∪ negP ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        rcases turn_fiber x y he.symm with rfl|rfl
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (h|h)
        · exact ⟨x,h,rfl⟩
        · exact ⟨negP x,h,negP_turn x⟩
    rw [e]
    exact hV.union (hV.preimage negP_cont)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro t
  obtain ⟨V,W,hV,hW,h₁,h₂,dis⟩ := t2_separation (negP_ne t).symm
  let S := V ∩ negP ⁻¹' W
  have hs : IsOpen S := hV.inter (hW.preimage negP_cont)
  refine ⟨S,hs.mem_nhds ⟨h₁,h₂⟩,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨turn_cont.comp continuous_subtype_val,?_,ho.comp hs.isOpenMap_subtype_val⟩⟩
  intro x y e
  rcases turn_fiber x.val y.val e with h|h
  · exact Subtype.ext h.symm
  · exact (Set.disjoint_left.mp dis y.property.1 (h.symm ▸ (show negP x.val ∈ W from x.property.2))).elim

def chart : Pair ≃ₜ Spin :=
  (Equiv.ofBijective spin ⟨spin_inj,spin_onto⟩).toHomeomorphOfContinuousClosed
    spin_cont spin_cont.isClosedMap

def project := turn ∘ chart.symm
lemma proj_spin (t : Pair) : project (spin t) = turn t :=
  congrArg turn (chart.symm_apply_apply t)

lemma R_scale (p q : ℍ) (z : ℂ) (v : Spinor) : R p q (z • v) = z • R p q v := by
  have h : W (z • v) = z • W v := by
    funext ⟨i,j,k,l⟩
    simp [W]; ring
  simp only [R,G,h,← smul_sub,← smul_add,c_scale]
  exact smul_comm _ _ _

lemma cover : Cover project := by
  refine ⟨turn_cover.comp_homeomorph chart.symm,turn_onto.comp chart.symm.surjective,?_,?_,?_⟩
  · intro u v
    obtain ⟨t,rfl⟩ := spin_onto u
    obtain ⟨s,rfl⟩ := spin_onto v
    rw [proj_spin,proj_spin]
    have hn : (spin (negP t)).val = -(spin t).val := R_neg _ _
    rw [← hn]
    constructor
    · intro h
      exact (turn_fiber t s h).imp (congrArg (fun x => (spin x).val)) (congrArg (fun x => (spin x).val))
    · rintro (h|h)
      · rw [spin_inj (Subtype.ext h)]
      · rw [spin_inj (show spin s = spin (negP t) from Subtype.ext h),negP_turn]
  · intro u
    obtain ⟨t,rfl⟩ := spin_onto u
    exact ⟨spin (negP t),R_neg _ _,fun h => negP_ne t (spin_inj h)⟩
  · intro u y v
    obtain ⟨t,rfl⟩ := spin_onto u
    rw [proj_spin]
    change R t.1.val t.2.val (bOp y v) = bOp (rot t.1.val t.2.val y) (R t.1.val t.2.val v)
    rw [b_eq,b_eq,R_scale,intertwine]

section Rotations
open Submodule
abbrev Orth := ℍ ≃ₗᵢ[ℝ] ℍ
def detO (f : Orth) := LinearMap.det f.toLinearMap
def mirror (x : ℍ) : Orth := (ℝ ∙ x)ᗮ.reflection

lemma mirror_apply (s : A) (y : ℍ) :
    mirror s.val y = -QuaternionLiftSpec.refl s y := by
  unfold mirror QuaternionLiftSpec.refl
  rw [reflection_orthogonal_apply,reflection_singleton_apply,s.property,
    Quaternion.inner_def]
  simp only [RCLike.ofReal_one,one_pow,div_one]
  have e := congrArg (fun z : ℍ => z * s.val) (Quaternion.self_add_star (s.val * star y))
  simp only [add_mul,star_mul,star_star,mul_assoc,unitL,mul_one,
    Quaternion.coe_mul_eq_smul] at e
  simp only [two_smul]
  rw [two_mul] at e
  rw [← e,add_sub_cancel_right,mul_assoc]

lemma mirror_det (x : ℍ) (hx : x ≠ 0) : detO (mirror x) = -1 := by
  unfold detO mirror
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton hx,pow_one]

lemma det_mul (f g : Orth) : detO (f*g) = detO f * detO g :=
  LinearMap.det_comp f.toLinearMap g.toLinearMap

lemma mirror_pair (x y : A) (f : Orth) :
    ⇑(mirror x.val * (mirror y.val * f)) =
      QuaternionLiftSpec.refl x ∘ QuaternionLiftSpec.refl y ∘ f := by
  funext z
  change mirror x.val (mirror y.val (f z)) = _
  rw [mirror_apply y,map_neg,mirror_apply,neg_neg]
  rfl
lemma unit_ne (s : A) : s.val ≠ 0 := by
  intro h
  have e := s.property
  simp [h] at e

lemma word_of_det (f : Orth) (hf : detO f = 1) : EvenWord QuaternionLiftSpec.refl f := by
  obtain ⟨l,_,hl⟩ := f.reflections_generate_dim
  let P (g : Orth) := (detO g = 1 ∧ EvenWord QuaternionLiftSpec.refl g) ∨
    (detO g = -1 ∧ ∃ (s : A) (r : Orth), g = mirror s.val * r ∧ EvenWord QuaternionLiftSpec.refl r)
  have h (l : List ℍ) : P (l.map mirror).prod := by
    induction l with
    | nil =>
      left
      exact ⟨show LinearMap.det (LinearMap.id : ℍ →ₗ[ℝ] ℍ) = 1 by simp,.nil⟩
    | cons x l ih =>
      rw [List.map_cons,List.prod_cons]
      by_cases hx : x = 0
      · have e : mirror x = 1 := by
          ext1 v
          apply reflection_mem_subspace_eq_self; simp [hx]
        rw [e,one_mul]
        exact ih
      let s : A := ⟨‖x‖⁻¹ • x,by rw [norm_smul]; simp [hx]⟩
      have e : mirror s.val = mirror x := by
        simp only [mirror,s,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
          (inv_ne_zero (norm_ne_zero_iff.mpr hx)))]
      rcases ih with ⟨d,w⟩|⟨d,t,r,eq,w⟩
      · exact .inr ⟨by rw [det_mul,mirror_det x hx,d,mul_one],s,_,by rw [e],w⟩
      · left
        refine ⟨by rw [det_mul,mirror_det x hx,d,neg_mul_neg,one_mul],?_⟩
        rw [eq,← e,mirror_pair]
        exact .pair s t w
  have he : P f := hl.symm ▸ h l
  exact he.elim And.right fun h => by linarith [h.1]

/-- The reflection model of rotations has precisely the SO(4) transformations. -/
theorem rotation_iff (f : ℍ → ℍ) : EvenWord QuaternionLiftSpec.refl f ↔
    ∃ g : Orth, detO g = 1 ∧ ⇑g = f := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨1,show LinearMap.det (LinearMap.id : ℍ →ₗ[ℝ] ℍ) = 1 by simp,rfl⟩
    | pair x y _ ih =>
      obtain ⟨g,d,rfl⟩ := ih
      exact ⟨mirror x.val * (mirror y.val*g),by
        rw [det_mul,det_mul,mirror_det _ (unit_ne x),mirror_det _ (unit_ne y),d]
        norm_num,mirror_pair x y g⟩
  · rintro ⟨g,d,rfl⟩
    exact word_of_det g d

end Rotations

lemma Wsq (v : Spinor) : W (W v) = v := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases k <;> simp [W,RealSymbolSpec.sign]
lemma W_real (v : Spinor) : κ (W v) = W (κ v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases k <;> simp [W,κ,RealSymbolSpec.sign]
lemma W_lin (z : ℂ) (v w : Spinor) : W (z • v + w) = z • W v + W w := by
  funext ⟨i,j,k,l⟩
  simp [W]; ring
lemma W_par (v : Spinor) : parity (W v) = W (parity v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [W,parity,degree]
lemma W_a (x : ℍ) (v : Spinor) : W (a x v) = a x (W v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [W,a,create,contract,gradedSum,RealSymbolSpec.sign] <;> ring
lemma W_b (x : ℍ) (v : Spinor) : W (bOp x v) = -bOp x (W v) := by
  rw [b_eq,b_eq]
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [W,c,gradedSum,RealSymbolSpec.sign] <;> ring
lemma W_neg (p q : ℍ) (v : Spinor) : W (R p q v) = R (-p) q v := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [W,R,G,c,gradedSum,coords,RealSymbolSpec.sign] <;> ring
lemma c_a (x y : ℍ) (v : Spinor) : c y (a x v) = -a x (c y v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [c,a,create,contract,gradedSum,RealSymbolSpec.sign] <;> ring

lemma R_mul_aux (p q : ℍ) {f} (h : EvenWord (fun x => bOp x.val) f) :
    ∃ t : Pair, (spin t).val = f ∧
    ∀ v, f (R p q v) = R (t.1.val*p) (t.2.val*q) v := by
  induction h with
  | nil =>
    refine ⟨(o,o),funext base,fun v => ?_⟩
    simp [o]
  | pair x y h ih =>
    obtain ⟨t,rfl,e⟩ := ih
    refine ⟨nextPair x y t,(pair_step _ _ _ _).symm,fun v => ?_⟩
    simp only [Function.comp_apply,e]
    have a := congrFun (pair_step x.val y.val (t.1.val*p) (t.2.val*q)) v
    simpa only [Function.comp_apply,nextPair,neg_mul,mul_assoc] using a

lemma R_mul (s t : A) (p q : ℍ) (v : Spinor) :
    R s.val t.val (R p q v) = R (s.val*p) (t.val*q) v := by
  obtain ⟨u,e,f⟩ := R_mul_aux p q (good s t).1
  have hu : u = (s,t) := spin_inj (Subtype.ext e)
  subst u
  exact f v

/-- This choice of lift gives δ = +1 in the ordered quaternion basis. -/
def U (s : A) := spin (s,o)
def invS (s : A) : A := ⟨star s.val,by simp [s.property]⟩
lemma U_left (s : A) (v : Spinor) : (U (invS s)).val ((U s).val v) = v := by
  change R (invS s).val o.val (R s.val 1 v) = v
  rw [R_mul]
  simp [invS,o,unitL,base]
lemma U_right (s : A) (v : Spinor) : (U s).val ((U (invS s)).val v) = v := by
  change R s.val o.val (R (star s.val) 1 v) = v
  rw [R_mul]
  simp [o,unitR,base]
lemma contU : Continuous U := spin_cont.comp (continuous_id.prodMk continuous_const)
lemma contInv : Continuous invS := continuous_subtype_val.star.subtype_mk _
lemma U_scale (s : A) (z : ℂ) (v : Spinor) :
    (U s).val (z • v) = z • (U s).val v := R_scale _ _ _ _
lemma c_add (x : ℍ) (v w : Spinor) : c x (v+w) = c x v + c x w := by
  funext ⟨i,j,k,l⟩
  simp [c,gradedSum]; ring
lemma c_par (x : ℍ) (v : Spinor) : parity (c x v) = -c x (parity v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [parity,c,gradedSum,degree] <;> ring
lemma c_real (x : ℍ) (v : Spinor) : κ (c x v) = c x (κ v) := by
  funext ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> simp [κ,c,coords,gradedSum,RealSymbolSpec.sign]
lemma c_neg (x : ℍ) (v : Spinor) : c x (-v) = -c x v := by
  simpa using c_scale x (-1) v

lemma words (f : Spin) (v w : Spinor) :
    f.val (v+w) = f.val v + f.val w ∧
    parity (f.val v) = f.val (parity v) ∧ κ (f.val v) = f.val (κ v) := by
  rcases f with ⟨f,h⟩
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | pair x y h ih =>
    have e (a b : ℍ) (u : Spinor) : bOp a (bOp b u) = -c a (c b u) := by
      rw [b_eq,b_eq,c_scale,smul_smul,Complex.I_mul_I,neg_one_smul]
    have pn (u : Spinor) : parity (-u) = -parity u := by funext m; simp [parity]
    have kn (u : Spinor) : κ (-u) = -κ u := by funext m; simp [κ]
    dsimp only at ih
    simp only [Function.comp_apply,e,ih.1,c_add,pn,c_par,c_neg,neg_neg,ih.2.1,kn,c_real,ih.2.2]
    simp [neg_add_rev,add_comm]

lemma liftU : Lift project U 1 := by
  refine ⟨contU,.inl rfl,?_,?_⟩
  · intro s y
    rw [U,proj_spin]
    change s.val*y*star (1 : ℍ) = _
    simp
  · intro s v
    rw [one_smul,volume]
    exact (W_neg s.val 1 v).symm

lemma U_a (s : A) (x : ℍ) (v : Spinor) :
    (U s).val (a x v) = a x ((U s).val v) := by
  have h (f : Spin) : f.val (a x v) = a x (f.val v) := by
    rcases f with ⟨f,h⟩
    induction h with
    | nil => rfl
    | pair y z h ih =>
      have e (p q : ℍ) (u : Spinor) : bOp p (bOp q u) = -c p (c q u) := by
        rw [b_eq,b_eq,c_scale,smul_smul,Complex.I_mul_I,neg_one_smul]
      have an (w : Spinor) : a x (-w) = -a x w := by
        funext ⟨i,j,k,l⟩
        simp [a,create,contract,gradedSum]; ring
      simp only [Function.comp_apply,e]
      dsimp only at ih
      rw [ih,c_a,c_neg,c_a,neg_neg,an]
  exact h _

lemma U_D (s : A) (x y : ℍ) (v : Spinor) :
    (U s).val (D x y v) = D x (s.val*y) ((U s).val v) := by
  unfold D
  rw [(words _ _ _).1,U_a,cover.2.2.2.2,liftU.2.2.1]

lemma U_W (s : A) (v : Spinor) : (U s).val (W v) = W ((U s).val v) := by
  have e : W v = R (-1) 1 v := by simpa only [base] using W_neg 1 1 v
  change R s.val o.val (W v) = W (R s.val o.val v)
  rw [e,R_mul,W_neg,mul_neg_one,mul_one]

lemma k_lin (z : ℂ) (v w : Spinor) : κ (z • v + w) = conj z • κ v + κ w := by
  funext m; simp [κ]

lemma t_lin (z : ℂ) (v w : Spinor) : τ 1 (z • v + w) = conj z • τ 1 v + τ 1 w := by
  simp only [τ,one_smul,volume,k_lin,W_lin]

lemma k_sq (v : Spinor) : κ (κ v) = v := by funext m; simp [κ]
lemma t_sq (v : Spinor) : τ 1 (τ 1 v) = v := by
  simp only [τ,one_smul,volume,W_real,Wsq,k_sq]

lemma t_D (x y : ℍ) (v : Spinor) : τ 1 (D x y v) = D x y (τ 1 v) := by
  have hn : bOp (-y) (κ v) = -bOp y (κ v) := by
    rw [b_eq,b_eq]
    funext ⟨i,j,k,l⟩
    simp [c,coords,gradedSum]; ring
  have wa (u w : Spinor) : W (u+w) = W u + W w := by simpa using W_lin 1 u w
  have wn (u : Spinor) : W (-u) = -W u := by funext ⟨i,j,k,l⟩; simp [W]
  simp only [τ,one_smul,volume,(RealSymbol.algebra.2.2 x y v).2.1]
  unfold D
  rw [wa,W_a,hn,wn,W_b,neg_neg]

lemma laws : Laws U 1 := by
  refine ⟨fun v => ?_,t_lin,fun x y v => ?_,fun s x y v => ⟨U_D s x y v,?_⟩⟩
  · have kp : parity (κ v) = κ (parity v) := by funext m; simp [parity,κ]
    simp only [k_sq,τ,volume,one_smul,Wsq,W_real,W_par,kp,and_self]
  · exact ⟨by rw [volume,volume,W_a],by rw [volume,volume,W_b],t_D x y v⟩
  · rw [liftU.2.2.2,one_smul,τ,one_smul,volume,volume,U_W,Wsq,(words (U s) v v).2.2]

def block (i : Bool) : Submodule ℂ Spinor where
  carrier := {v | parity v = RealSymbolSpec.sign i • v}
  add_mem' := by
    intro v w hv hw
    change parity v = _ at hv
    change parity w = _ at hw
    change parity (v+w) = _
    rw [smul_add,← hv,← hw]
    funext m; simp [parity,mul_add]
  zero_mem' := by
    change parity 0 = _
    funext m; simp [parity]
  smul_mem' := by
    intro z v hv
    change parity v = _ at hv
    change parity (z • v) = _
    rw [smul_comm,← hv]
    funext m; simp [parity]; ring

structure Form where
  r : Spinor → Spinor
  lin : ∀ (z : ℂ) v w, r (z • v + w) = conj z • r v + r w
  sq : ∀ v, r (r v) = v
  par : ∀ v, parity (r v) = r (parity v)

def tauForm : Form := ⟨τ 1,t_lin,t_sq,fun v => (laws.1 v).2.2.2.2⟩
def conjForm : Form := ⟨κ,k_lin,k_sq,by intro v; funext m; simp [parity,κ]⟩
lemma Form.scale (r : Form) (z : ℂ) (v : Spinor) : r.r (z • v) = conj z • r.r v := by
  have h : r.r 0 = 0 := by
    have e := r.lin 1 0 0
    simp at e
    exact e
  simpa [h] using r.lin z v 0

def realMap (r : Form) (i : Bool) : block i →ₛₗ[starRingEnd ℂ] block i where
  toFun v := ⟨r.r v.val, by
    change parity _ = _
    rw [r.par,show parity v.val = _ from v.property,r.scale]
    cases i <;> simp [RealSymbolSpec.sign]⟩
  map_add' v w := Subtype.ext (by simpa using r.lin 1 v.val w.val)
  map_smul' z v := Subtype.ext (r.scale z v.val)

variable {X : Type} [TopologicalSpace X]

def bundle (t : Action X) (r : Form) (i : Bool) : RealBundle t where
  F _ := {carrier := block i}
  U _ := Set.univ
  isOpen _ := isOpen_univ
  mem _ := Set.mem_univ _
  put _ _ := LinearMap.id
  get _ _ := LinearMap.id
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl
  changeChart _ _ _ := continuousOn_const
  lift _ := realMap r i
  square _ _ := heq_of_eq (Subtype.ext (r.sq _))
  continuous _ _ _ := continuousOn_const

def frame (t : Action X) (r : Form) (i : Bool) : Frame (bundle t r i) i r.r where
  read _ := (block i).subtype
  inj _ := Subtype.val_injective
  image _ v := ⟨by rintro ⟨w,rfl⟩; exact w.property,fun h => ⟨⟨v,h⟩,rfl⟩⟩
  real _ _ := rfl
  global _ := rfl
  const _ _ _ := rfl

lemma D_add (x y : ℍ) (v w : Spinor) : D x y (v+w) = D x y v + D x y w := by
  funext ⟨i,j,k,l⟩
  simp only [D,a,bOp,create,contract,gradedSum,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma D_smul (x y : ℍ) (z : ℂ) (v : Spinor) : D x y (z • v) = z • D x y v := by
  funext ⟨i,j,k,l⟩
  simp only [D,a,bOp,create,contract,gradedSum,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma D_neg (x y : ℍ) (v : Spinor) : D x y (-v) = -D x y v := by
  simpa using D_smul x y (-1) v

lemma D_mem (x y : ℍ) (i : Bool) (v : block i) : D x y v.val ∈ block (!i) := by
  change parity _ = _
  rw [(RealSymbol.algebra.2.2 x y v.val).2.2.1,show parity v.val = _ from v.property,D_smul]
  cases i <;> simp [RealSymbolSpec.sign]

lemma D_sq (x y : ℍ) (h : ‖x‖^2 + ‖y‖^2 = 1) (v : Spinor) : D x y (D x y v) = -v := by
  rw [(RealSymbol.algebra.2.2 x y v).1,h]
  simp

def seamMap (x y : ℍ) (h : ‖x‖^2 + ‖y‖^2 = 1) : block false ≃ₗ[ℂ] block true where
  toFun v := ⟨D x y v.val,D_mem x y false v⟩
  invFun v := ⟨-D x y v.val,(block false).neg_mem (D_mem x y true v)⟩
  left_inv v := Subtype.ext (show -D x y (D x y v.val) = v.val by rw [D_sq x y h,neg_neg])
  right_inv v := Subtype.ext (show D x y (-D x y v.val) = v.val by rw [D_neg,D_sq x y h,neg_neg])
  map_add' v w := Subtype.ext (D_add _ _ _ _)
  map_smul' z v := Subtype.ext (D_smul _ _ _ _)

lemma D_cont (v : Spinor) : Continuous (fun z : ℍ × ℍ => D z.1 z.2 v) := by
  apply continuous_pi
  rintro ⟨i,j,k,l⟩
  simp only [D,a,bOp,create,contract,gradedSum,coords,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  split_ifs <;> fun_prop

variable {X : Type} [TopologicalSpace X] {t : Action X}

def triple (L : Locus t) (r : Form) (x y : L.set → ℍ)
    (cx : Continuous x) (cy : Continuous y)
    (h : ∀ p, ‖x p‖^2 + ‖y p‖^2 = 1)
    (eqv : ∀ (p : L.set) v, let q : L.set := ⟨_,L.inv _ p.property⟩
                   D (x q) (y q) (r.r v) = r.r (D (x p) (y p) v)) :
    Triple L where
  E := bundle t r false
  F := bundle t r true
  a := {
    e := fun p => seamMap _ _ (h p)
    real := fun p v => Subtype.ext (eqv p _)
    cont := by
      intro i j v
      let w : block false := v
      have c := (D_cont w.val).comp (cx.prodMk cy)
      exact (c.subtype_mk (fun p => D_mem (x p) (y p) false w)).continuousOn
    back := by
      intro i j v
      let w : block true := v
      have c := (D_cont w.val).comp (cx.prodMk cy)
      exact (c.neg.subtype_mk (fun p => (block false).neg_mem
        (D_mem (x p) (y p) true w))).continuousOn }

/-- Clutching in the real form fixed by the volume operator times conjugation. -/
def original : Triple rim :=
  triple rim tauForm (fun p => p.val.val.1) (fun p => p.val.val.2)
    (by fun_prop) (by fun_prop) (fun p => p.property) (fun p v => (t_D _ _ _).symm)
def transported : Triple rimA :=
  triple rimA conjForm (fun p => p.val.2.val.1) (fun p => p.val.1.val * p.val.2.val.2)
    (by fun_prop) (by fun_prop) (fun p => by
      rw [norm_mul,p.val.1.property,one_mul]
      exact p.property) (by
        intro p v
        change D p.val.2.val.1 (-p.val.1.val * p.val.2.val.2) (κ v) =
          κ (D p.val.2.val.1 (p.val.1.val * p.val.2.val.2) v)
        rw [neg_mul,(RealSymbol.algebra.2.2 _ _ _).2.1])

def blockU (i : Bool) (s : A) (v : block i) : block i :=
  ⟨(U s).val v.val,by
    change parity _ = _
    rw [(words (U s) v.val v.val).2.1,show parity v.val = _ from v.property,U_scale]⟩

def changeBlock (i : Bool) (s : A) : block i ≃ₗ[ℂ] block i where
  toFun := blockU i s
  invFun := blockU i (invS s)
  left_inv _ := Subtype.ext (U_left _ _)
  right_inv _ := Subtype.ext (U_right _ _)
  map_add' v w := Subtype.ext (words (U s) v.val w.val).1
  map_smul' _ _ := Subtype.ext (U_scale _ _ _)

lemma blockCont (i : Bool) (v : block i) : Continuous (fun s => blockU i s v) := by
  have h : Continuous (fun s => (U s).val v.val) :=
    (continuous_apply v.val).comp (continuous_subtype_val.comp contU)
  exact h.subtype_mk (fun s => (blockU i s v).property)

def bundleIso (i : Bool) : Iso (pull (bundle (fixed Ball) tauForm i) proj)
    (bundle (times antipodal (fixed Ball)) conjForm i) where
  e p := changeBlock i p.1
  intertwine p v := Subtype.ext ((laws.2.2.2 p.1 0 0 (show block i from v).val).2)
  continuous _ _ v := ((blockCont i v).comp (show Continuous (fun p : A × Ball => p.1) from continuous_fst)).continuousOn
  inverse _ _ v := ((blockCont i v).comp (contInv.comp (show Continuous (fun p : A × Ball => p.1) from continuous_fst))).continuousOn

local instance ballCompact : CompactSpace Ball := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℍ × ℍ) 1).of_isClosed_subset
  · change IsClosed {p : ℍ × ℍ | ‖p.1‖^2 + ‖p.2‖^2 ≤ 1}
    exact isClosed_le (by fun_prop) continuous_const
  intro p hp
  change ‖p.1‖^2 + ‖p.2‖^2 ≤ 1 at hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖]

section SphereBridge
open Topology RealGluing RealGluing.Sequence JointGeometry.Spectra.Specs
open scoped OnePoint
abbrev L2 := WithLp 2 (ℍ × ℍ)
def interiorDisk := ((WithLp.homeomorphProd 2 ℍ ℍ).symm.trans (Homeomorph.unitBall (E := L2)))
lemma energy (x : L2) : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 x

lemma inside (x : Metric.ball (0 : L2) 1) :
    ‖x.val.ofLp.1‖ ^ 2 + ‖x.val.ofLp.2‖ ^ 2 < 1 := by
  rw [← energy]
  have h := x.property
  rw [Metric.mem_ball,dist_zero_right] at h
  nlinarith [norm_nonneg x.val]

def radial (x : ℍ × ℍ) : Ball :=
  ⟨(interiorDisk x).val.ofLp,(inside (interiorDisk x)).le⟩
lemma radial_emb : IsOpenEmbedding radial := by
  have h : IsOpenEmbedding ((Subtype.val : Ball → ℍ × ℍ) ∘ radial) :=
    (WithLp.homeomorphProd 2 ℍ ℍ).isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp interiorDisk.isOpenEmbedding)
  exact (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨h.continuous.subtype_mk _,h.injective.of_comp,fun s hs => by
      have e : radial '' s = (Subtype.val : Ball → ℍ × ℍ) ⁻¹' ((Subtype.val ∘ radial) '' s) := by
        ext b
        simp [Subtype.ext_iff]
      rw [e]
      exact (h.isOpenMap _ hs).preimage continuous_subtype_val⟩

lemma radial_ne (x : ℍ × ℍ) : radial x ∉ rim.set := (inside (interiorDisk x)).ne

lemma radial_cover (b : Ball) (hb : b ∉ rim.set) : ∃ x, radial x = b := by
  let w := WithLp.toLp 2 b.val
  have h : ‖w‖^2 < 1 := by rw [energy]; exact lt_of_le_of_ne b.property hb
  have h' : w ∈ Metric.ball (0 : L2) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith
  obtain ⟨x,hx⟩ := interiorDisk.surjective ⟨w,h'⟩
  exact ⟨x,Subtype.ext (congrArg (fun z => z.val.ofLp) hx)⟩

lemma diskChart : Nonempty (RealSymbol.Chart (quotient rim) (ℍ × ℍ)) := by
  classical
  have hn : rim.set.Nonempty := ⟨⟨(1,0),by simp⟩,by change ‖(1 : ℍ)‖^2 + ‖(0 : ℍ)‖^2 = 1; simp⟩
  unfold quotient RealSpec.pairSpace
  rw [dite_eq_left hn]
  let q := Quot.mk (collapseRel (· ∈ rim.set))
  have sep (x : ℍ × ℍ) (p : Ball) (h : q (radial x) = q p) : radial x = p :=
    (quot_sep (A := rim.set) h).resolve_right fun e => radial_ne x e.1
  refine ⟨⟨q ∘ radial,.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp radial_emb.continuous)
    (fun x y h => radial_emb.injective (sep x _ h)) ?_,?_,?_⟩⟩
  · intro s hs
    change IsOpen (q ⁻¹' ((q ∘ radial) '' s))
    have h : q ⁻¹' ((q ∘ radial) '' s) = radial '' s := by
      ext p
      exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,sep x _ e⟩,fun ⟨x,hx,e⟩ => ⟨x,hx,congrArg q e⟩⟩
    rw [h]
    exact radial_emb.isOpenMap _ hs
  · exact fun x h => radial_ne x ((sep x hn.choose h).symm ▸ hn.choose_spec)
  · rintro ⟨p⟩
    by_cases h : p ∈ rim.set
    · exact .inl (Quot.sound (r := collapseRel (· ∈ rim.set)) (a := p)
        (b := hn.choose) ⟨h,hn.choose_spec⟩)
    obtain ⟨x,rfl⟩ := radial_cover p h
    exact .inr ⟨x,rfl⟩
/-- The relative clutching sphere agrees with the one-point model used in
the transported balanced product. Both base involutions are trivial. -/
theorem clutchSphere : ∃ e : eight.base ≃ₜ (quotient rim).base,
    e eight.base.point = (quotient rim).base.point ∧
    ∀ p, e (eight.action.act p) = (quotient rim).action.act (e p) := by
  let := quotient_compact rim
  let := quotient_haus rim
  obtain ⟨d⟩ := diskChart
  have hf (p : (quotient rim).base) : (quotient rim).action.act p = p := by
    rcases quotient_cover rim p with hp|⟨x,rfl⟩
    · rw [hp]; exact (quotient rim).fixed
    · exact ((collapseMap rim).eqv x).symm
  refine ⟨d.homeo,rfl,?_⟩
  intro p
  rw [hf]
  change d.homeo ((sphere (RealGluingSpec.fixed (ℍ × ℍ))).action.act p) = d.homeo p
  change OnePoint (ℍ × ℍ) at p
  induction p using OnePoint.rec <;> rfl

end SphereBridge

theorem result : QuaternionLiftSpec.result := by
  obtain ⟨C⟩ := RealGluing.gluingCore rim
  refine ⟨project,U,1,C.cl original,cover,liftU,laws,C,original,transported,
    frame _ tauForm false,frame _ tauForm true,frame _ conjForm false,
    frame _ conjForm true,bundleIso false,bundleIso true,rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro p v
  exact Subtype.ext (U_D p.val.1 p.val.2.val.1 p.val.2.val.2 (show block false from v).val)

end IndexGeometry.TOP05.QuaternionLift
