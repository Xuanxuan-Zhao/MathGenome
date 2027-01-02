import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.QuaternionLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EightCoefficient

noncomputable section
namespace IndexGeometry.TOP05.EightCoefficient
open RealSpec RealGluingSpec RealSymbolSpec BalancedSpec RealPencilSpec QuaternionLiftSpec
open RealGluing RealGluing.Sequence RealGluing.Descent RealSymbol RealSymbol.Compactification
open Topology Set EightCoefficientSpec
open scoped Quaternion OnePoint ComplexConjugate
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

abbrev W := ℍ × ℍ
local instance : CompactSpace balancedSphere.base := inferInstanceAs (CompactSpace S)
local instance : T2Space balancedSphere.base := inferInstanceAs (T2Space S)
attribute [local instance] smashHaus smashCompact QuaternionLift.ballCompact

def grouping : Four ≃ₜ (((ℂ × ℂ) × ℂ) × ℂ) where
  toFun w := (((w.1,w.2.1),w.2.2.1),w.2.2.2)
  invFun p := (p.1.1.1,p.1.1.2,p.1.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def chart : Chart smashFour Four :=
  let c := ((complexChart.join complexChart).join complexChart).join complexChart
  ⟨c.f ∘ grouping,c.emb.comp grouping.isOpenEmbedding,fun x => c.ne _,
    fun p => (c.cover p).imp_right fun ⟨w,h⟩ =>
      ⟨grouping.symm w,by rw [Function.comp_apply,Homeomorph.apply_symm_apply,h]⟩⟩

def rot : (A × W) ≃ₜ (A × W) where
  toFun p := (p.1,p.2.1,p.1.val * p.2.2)
  invFun p := (p.1,p.2.1,star p.1.val * p.2.2)
  left_inv p := by simp only [← mul_assoc,Quaternion.star_mul_self,unitSq,Quaternion.coe_one,one_mul]
  right_inv p := by simp only [← mul_assoc,Quaternion.self_mul_star,unitSq,Quaternion.coe_one,one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def coordMap := splitCoords.toContinuousLinearEquiv.toHomeomorph
def inc (p : W) := chart.f (coordMap p)
def twistPt (s : A) (p : W) := (p.1,s.val * p.2)

lemma actFinite (p : W) :
    cubeAction.act (finitePt (coordMap p)) = finitePt (coordMap (p.1,-p.2)) := by
  change _ = finitePt (z p.1 (-p.2))
  rw [conjugate_z]
  rfl

lemma rotationMap :
    ∃ f : Map (times antipodal eight.action) smashFour.action,
      (∀ s : A, f.f (s,(∞ : OnePoint W)) = smashFour.base.point) ∧
      ∀ (s : A) (p : W), f.f (s,(↑p : OnePoint W)) = inc (twistPt s p) := by
  let c : Chart (smashSpace RealSymbolSpec.plus eight) (A × W) := aChart.join (affine (RealGluingSpec.fixed W))
  let j : A × eight.base → (smashSpace plus eight).base :=
    fun p => pt plus eight ((ins antipodal).f p.1) p.2
  have cj : Continuous j := continuous_quot_mk.comp
    ((ins antipodal).f.continuous.prodMap continuous_id)
  let g := chart.homeo ∘ coordMap.onePointCongr ∘
    OnePoint.map (Prod.snd : A × W → W) ∘ rot.onePointCongr ∘ c.homeo.symm ∘ j
  have cg : Continuous g := by
    have h : Continuous (OnePoint.map (Prod.snd : A × W → W)) := by
      apply OnePoint.continuous_map continuous_snd
      intro t ht
      obtain ⟨k,⟨hk,hc⟩,hs⟩ := Filter.hasBasis_coclosedCompact.mem_iff.mp ht
      exact Filter.hasBasis_coclosedCompact.mem_iff.mpr ⟨univ ×ˢ k,⟨isClosed_univ.prod hk,
        isCompact_univ.prod hc⟩,fun x hx => hs (fun h => hx ⟨trivial,h⟩)⟩
    exact chart.homeo.continuous.comp (coordMap.onePointCongr.continuous.comp
      (h.comp (rot.onePointCongr.continuous.comp (c.homeo.symm.continuous.comp cj))))
  have inf (s : A) : g (s,(∞ : OnePoint W)) = smashFour.base.point := by
    have e : j (s,(∞ : OnePoint W)) = c.homeo ∞ := pt_zero _ _ _ _ (.inr rfl)
    simp only [g,Function.comp_apply,e,Homeomorph.symm_apply_apply]
    rfl
  have fin (s : A) (p : W) : g (s,(↑p : OnePoint W)) = inc (twistPt s p) := by
    have e : j (s,(↑p : OnePoint W)) = c.homeo (↑(s,p) : OnePoint (A × W)) := rfl
    simp only [g,Function.comp_apply,e,Homeomorph.symm_apply_apply]
    rfl
  refine ⟨⟨⟨g,cg⟩,?_⟩,inf,fin⟩
  rintro ⟨s,p⟩
  change OnePoint W at p
  induction p using OnePoint.rec with
  | infty =>
    change g (antipodal.act s,(∞ : OnePoint W)) = smashFour.action.act (g (s,(∞ : OnePoint W)))
    rw [inf,inf,Pointed.fixed]
  | coe p =>
    change g (antipodal.act s,(↑p : OnePoint W)) = smashFour.action.act (g (s,(↑p : OnePoint W)))
    rw [fin,fin]
    change inc (p.1,-s.val * p.2) = smashFour.action.act (crushFour.f (finitePt (coordMap (twistPt s p))))
    erw [neg_mul,← crushFour.eqv,actFinite]
    rfl

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {t : Action X} {u : Action Y}

lemma pinch [CompactSpace X] [T2Space Y] (B : Locus t) (j : Map t u)
    (hi : Function.Injective j.f) (ho : IsOpen (j.f '' B.setᶜ)) :
    ∃ k : Map u (quotient B).action, (∀ x, k.f (j.f x) = (collapseMap B).f x) ∧
      ∀ y, y ∉ j.f '' B.setᶜ → k.f y = (quotient B).base.point := by
  classical
  let q := collapseMap B
  let o := (quotient B).base.point
  let g (y : Y) := if h : y ∈ range j.f then q.f h.choose else o
  have inside (x) : g (j.f x) = q.f x := by
    unfold g
    rw [dite_eq_left (mem_range_self x)]
    exact congrArg q.f (hi (Exists.choose_spec (mem_range_self (f := j.f) x)))
  have outside (y) (h : y ∉ j.f '' B.setᶜ) : g y = o := by
    by_cases e : y ∈ range j.f
    · obtain ⟨x,rfl⟩ := e
      rw [inside]
      exact collapse_eq B ⟨x,Classical.byContradiction fun hx => h ⟨x,hx,rfl⟩⟩
    exact dite_eq_right e
  have cont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro s hs
    have eq : g ⁻¹' s = j.f '' (q.f ⁻¹' s) ∪ ((j.f '' B.setᶜ)ᶜ ∩ (fun _ : Y => o) ⁻¹' s) := by
      ext y
      change g y ∈ s ↔ _
      constructor
      · intro h
        by_cases e : y ∈ j.f '' B.setᶜ
        · obtain ⟨x,_,rfl⟩ := e
          exact .inl ⟨x,by rwa [inside] at h,rfl⟩
        exact .inr ⟨e,(outside y e) ▸ h⟩
      · rintro (⟨x,h,rfl⟩|⟨h,e⟩)
        · rw [inside]; exact h
        rw [outside y h]; exact e
    rw [eq]
    exact (((hs.preimage q.f.continuous).isCompact.image j.f.continuous).isClosed).union
      (ho.isClosed_compl.inter (hs.preimage continuous_const))
  refine ⟨⟨⟨g,cont⟩,?_⟩,inside,outside⟩
  intro y
  change g (u.act y) = (quotient B).action.act (g y)
  by_cases e : y ∈ range j.f
  · obtain ⟨x,rfl⟩ := e
    rw [← j.eqv,inside,inside,q.eqv]
  have en : u.act y ∉ range j.f := by
    rintro ⟨x,hx⟩
    exact e ⟨t.act x,by rw [j.eqv,hx,u.square]⟩
  unfold g
  rw [dite_eq_right en,dite_eq_right e]
  exact (quotient B).fixed.symm

lemma descendMap (B : Locus t) (C : Locus u) (j : Map t u) (h : MapsTo j.f B.set C.set) :
    ∃ k : Arrow (quotient B) (quotient C),
      ∀ x, k.f ((collapseMap B).f x) = (collapseMap C).f (j.f x) := by
  obtain ⟨k,hk,hp⟩ := quotient_lift B ((collapseMap C).f.comp j.f) (quotient C).base.point
    (fun x => collapse_eq C ⟨_,h x.property⟩)
  refine ⟨⟨⟨k,?_⟩,hp⟩,hk⟩
  intro y
  rcases quotient_cover B y with rfl|⟨x,rfl⟩
  · rw [Pointed.fixed,hp,Pointed.fixed]
  rw [← (collapseMap B).eqv,hk,hk]
  simp only [ContinuousMap.comp_apply,j.eqv,(collapseMap C).eqv]

lemma naturalClass [CompactSpace X] [T2Space X] {B : Locus t} {C : Locus u}
    (b : Classification B) (c : Classification C) {a : Triple B} {d : Triple C}
    {j : Map t u} {h : MapsTo j.f B.set C.set} (r : Restricts a d j h)
    (k : Arrow (quotient B) (quotient C))
    (hk : ∀ x, k.f ((collapseMap B).f x) = (collapseMap C).f (j.f x)) :
    (b.cl a).val = pullKR k.toMap (c.cl d).val := by
  obtain ⟨G,n,hd,he⟩ := (c.descent d _).mp rfl
  have hr := restrict_desc r k.toMap (fun x => (hk x).symm) k.pt.symm hd
  rw [value ((b.descent _ _).mp rfl) hr,he,map_sub,pulls,pulls,of_iso (pullTriv k.toMap n)]
end

def inner : Set W := {p | ‖p.1‖^2 + ‖p.2‖^2 < 1}
lemma innerOpen : IsOpen inner := isOpen_lt (by fun_prop) continuous_const
lemma inside_iff (p : Ball) : p ∉ rim.set ↔ p.val ∈ inner :=
  ⟨fun h => lt_of_le_of_ne p.property h, fun h => (show ‖p.val.1‖^2 + ‖p.val.2‖^2 < 1 from h).ne⟩

lemma incEmb : IsOpenEmbedding inc := chart.emb.comp coordMap.isOpenEmbedding
lemma incAct (p : W) : smashFour.action.act (inc p) = inc (p.1,-p.2) :=
  (crushFour.eqv (finitePt (coordMap p))).symm.trans (congrArg crushFour.f (actFinite p))

def outer : Locus cubeAction where
  set := crushFour.f ⁻¹' (inc '' inner)ᶜ
  closed := (incEmb.isOpenMap _ innerOpen).isClosed_compl.preimage crushFour.f.continuous
  inv x h := by
    rintro ⟨p,hp,e⟩
    apply h
    refine ⟨(p.1,-p.2),?_,?_⟩
    · simpa [inner] using hp
    rw [← incAct,e,crushFour.eqv,smashFour.action.square]

def evalPt (p : A × Ball) := twistPt p.1 p.2.val
lemma evalInner (p : A × Ball) : evalPt p ∈ inner ↔ p ∉ rimA.set := by
  change _ ↔ p.2 ∉ rim.set
  rw [inside_iff]
  simp [evalPt,twistPt,inner,norm_mul,p.1.property]

def toCube : Map (times antipodal (RealGluingSpec.fixed Ball)) cubeAction where
  f := ⟨fun p => finitePt (coordMap (evalPt p)),by
    have hc : Continuous finitePt := by unfold finitePt; fun_prop
    exact hc.comp (coordMap.continuous.comp (by unfold evalPt twistPt; fun_prop))⟩
  eqv p := by
    change finitePt (coordMap (p.2.val.1,-p.1.val * p.2.val.2)) = _
    rw [neg_mul]
    exact (actFinite (evalPt p)).symm

lemma toOuter : MapsTo toCube.f rimA.set outer.set := by
  intro p hp
  rintro ⟨v,hv,e⟩
  have h : v = evalPt p := incEmb.injective e
  exact (evalInner p).mp (h ▸ hv) hp

lemma centerInside : RealSymbolSpec.center ∉ outer.set := by
  intro h
  apply h
  refine ⟨0,by simp [inner],?_⟩
  change crushFour.f (finitePt (splitCoords 0)) = crushFour.f (finitePt 0)
  rw [map_zero]

lemma finiteOrPoint (p : Cube) :
    crushFour.f p = smashFour.base.point ∨ ∃ w, finitePt w = p := by
  rcases p with ⟨⟨⟨a,b⟩,c⟩,d⟩
  by_cases hd : d = ∞
  · exact .inl (pt_zero _ _ _ _ (.inr hd))
  by_cases hc : c = ∞
  · exact .inl (pt_zero _ _ _ _ (.inl (pt_zero _ _ _ _ (.inr hc))))
  by_cases hb : b = ∞
  · exact .inl (pt_zero _ _ _ _ (.inl (pt_zero _ _ _ _ (.inl (pt_zero _ _ _ _ (.inr hb))))))
  by_cases ha : a = ∞
  · exact .inl (pt_zero _ _ _ _ (.inl (pt_zero _ _ _ _ (.inl (pt_zero _ _ _ _ (.inl ha))))))
  obtain ⟨x,rfl⟩ := (complexChart.cover a).resolve_left ha
  obtain ⟨y,rfl⟩ := (complexChart.cover b).resolve_left hb
  obtain ⟨z,rfl⟩ := (complexChart.cover c).resolve_left hc
  obtain ⟨t,rfl⟩ := (complexChart.cover d).resolve_left hd
  exact .inr ⟨(x,y,z,t),rfl⟩

lemma crushFactor : ∃ k : Arrow smashFour (quotient outer),
    ∀ p, k.f (crushFour.f p) = (collapseMap outer).f p := by
  let q := collapseMap outer
  have base (p : Cube) (h : crushFour.f p = smashFour.base.point) :
      q.f p = (quotient outer).base.point := by
    apply collapse_eq outer ⟨p,?_⟩
    rintro ⟨x,_,e⟩
    exact chart.ne _ (e.trans h)
  let a : Cube := (((∞,∞),∞),∞)
  have ha : crushFour.f a = smashFour.base.point := rfl
  have sur : Function.Surjective crushFour.f := by
    intro x
    rcases chart.cover x with rfl|⟨w,rfl⟩
    · exact ⟨a,ha⟩
    exact ⟨finitePt w,rfl⟩
  have fac : Function.FactorsThrough q.f crushFour.f := by
    intro p t e
    rcases finiteOrPoint p with hp|⟨w,rfl⟩
    · exact (base p hp).trans (base t (e.symm.trans hp)).symm
    rcases finiteOrPoint t with ht|⟨v,rfl⟩
    · exact (base _ (e.trans ht)).trans (base t ht).symm
    exact congrArg (fun x => q.f (finitePt x)) (chart.emb.injective e)
  have hq := IsQuotientMap.of_surjective_continuous sur crushFour.f.continuous
  let k := hq.lift q.f fac
  have hk (x) : k (crushFour.f x) = q.f x := DFunLike.congr_fun (hq.lift_comp q.f fac) x
  refine ⟨⟨⟨k,?_⟩,?_⟩,hk⟩
  · intro x
    obtain ⟨p,rfl⟩ := sur x
    rw [← crushFour.eqv,hk,hk,q.eqv]
  erw [← ha,hk]
  exact base a ha

def ballIn : Map (RealGluingSpec.fixed Ball) eight.action :=
  ⟨⟨fun p => (↑p.val : OnePoint W),OnePoint.continuous_coe.comp continuous_subtype_val⟩,fun _ => rfl⟩
def familyIn : Map (times antipodal (RealGluingSpec.fixed Ball)) (times antipodal eight.action) :=
  ⟨⟨Prod.map id ballIn.f,continuous_id.prodMap ballIn.f.continuous⟩,fun _ => rfl⟩

lemma ballOpen : IsOpen (ballIn.f '' rim.setᶜ) := by
  have e : ballIn.f '' rim.setᶜ = (fun p : W => (↑p : OnePoint W)) '' inner := by
    ext x
    constructor
    · rintro ⟨p,h,rfl⟩
      exact ⟨_,(inside_iff p).mp h,rfl⟩
    rintro ⟨p,h,rfl⟩
    let b : Ball := ⟨p,(show ‖p.1‖^2 + ‖p.2‖^2 < 1 from h).le⟩
    exact ⟨b,(inside_iff b).mpr h,rfl⟩
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ innerOpen

lemma familyOpen : IsOpen (familyIn.f '' rimA.setᶜ) := by
  have e : familyIn.f '' rimA.setᶜ = univ ×ˢ (ballIn.f '' rim.setᶜ) := by
    ext x
    constructor
    · rintro ⟨p,h,rfl⟩
      exact ⟨trivial,p.2,h,rfl⟩
    rintro ⟨_,p,h,hp⟩
    exact ⟨(x.1,p),h,Prod.ext rfl hp⟩
  rw [e]
  exact isOpen_univ.prod ballOpen

open QuaternionLift
def unpack (i : Bool) (w : V) : Spinor := fun (a,b,c,d) =>
  if a == (((i ^^ b) ^^ c) ^^ d) then
    match b,c,d with
    | false,false,false => w.1.1.1
    | true,false,false => w.1.1.2
    | false,true,false => w.1.2.1
    | true,true,false => w.1.2.2
    | false,false,true => w.2.1.1
    | true,false,true => w.2.1.2
    | false,true,true => w.2.2.1
    | true,true,true => w.2.2.2
  else 0

lemma unpack_mem (i : Bool) (w : V) : unpack i w ∈ block i := by
  change parity _ = _
  funext ⟨a,b,c,d⟩
  cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [parity,degree,RealSymbolSpec.sign,unpack]

lemma unpack_read (i : Bool) (v : block i) : unpack i (readBlock i v.val) = v.val := by
  funext ⟨a,b,c,d⟩
  have h := congrFun (show parity v.val = RealSymbolSpec.sign i • v.val from v.property) (a,b,c,d)
  cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [parity,degree,RealSymbolSpec.sign,unpack,readBlock] at h ⊢ <;>
    first | linear_combination h / 2 | linear_combination -h / 2

def readEquiv (i : Bool) : block i ≃ₗ[ℂ] V where
  toFun v := readBlock i v.val
  invFun w := ⟨unpack i w,unpack_mem i w⟩
  left_inv v := Subtype.ext (unpack_read i v)
  right_inv w := by cases i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twistBlock (i : Bool) (v : block i) : block i :=
  ⟨RealSymbolSpec.twist v.val,by
    change parity _ = _
    rw [(algebra.2.1 _).2.2,show parity v.val = _ from v.property]
    funext m; simp [RealSymbolSpec.twist]; ring⟩

def convertBlock (i : Bool) : block i ≃ₗ[ℂ] V :=
  let t : block i ≃ₗ[ℂ] block i := {
    toFun := twistBlock i
    invFun := twistBlock i
    left_inv := fun v => Subtype.ext (algebra.2.1 v.val).1
    right_inv := fun v => Subtype.ext (algebra.2.1 v.val).1
    map_add' := by intro v w; apply Subtype.ext; change RealSymbolSpec.twist (v.val + w.val) = _
                   funext p; simp [twistBlock,RealSymbolSpec.twist,mul_add]
    map_smul' := by intro z v; apply Subtype.ext; change RealSymbolSpec.twist (z • v.val) = _
                    funext p; simp [twistBlock,RealSymbolSpec.twist]; ring }
  t.trans (readEquiv i)

lemma convertReal (i : Bool) (v : block i) :
    convertBlock i (realMap conjForm i v) = star (convertBlock i v) := by
  change readBlock i (RealSymbolSpec.twist (κ v.val)) = star (readBlock i (RealSymbolSpec.twist v.val))
  rw [← (algebra.2.1 _).2.1]
  rfl

local notation "C₀" => RealSymbolSpec.center
abbrev family := times antipodal (RealGluingSpec.fixed Ball)

def localIso {E : RealBundle cubeAction} (e : BasisAt E C₀ finiteCube V) (i : Bool) :
    Iso (bundle family conjForm i) (pull E toCube) := by
  let m : Morph (bundle family conjForm i) (pull E toCube) := {
    m := fun p => ((convertBlock i).trans (e.e (toCube.f p))).toLinearMap
    real := by
      intro p v
      change e.e _ (convertBlock i (realMap conjForm i v)) = _
      erw [convertReal]
      apply eq_of_heq
      refine HEq.trans ?_ (liftPull_heq E toCube p _).symm
      change HEq _ (E.lift _ (e.e _ (convertBlock i v)))
      rw [e.real]
      exact (show ∀ x y : Cube, x = y → HEq (e.e x (star (convertBlock i v)))
        (e.e y (star (convertBlock i v))) from fun _ _ h => by cases h; rfl) _ _ (toCube.eqv p)
    cont := by
      intro a b v
      have h := E.changeChart C₀ (toCube.f b) (e.e C₀ (convertBlock i v))
      apply (h.comp toCube.f.continuous.continuousOn
        (show MapsTo toCube.f ((bundle family conjForm i).U a ∩ (pull E toCube).U b) _
          from fun x hx => ⟨e.mem (finite_mem _),hx.2⟩)).congr
      intro x _
      dsimp only [Function.comp_apply]
      erw [e.chart _ (finite_mem _)]
      rfl }
  exact isoOfBijective m (fun p => ((convertBlock i).trans (e.e (toCube.f p))).bijective)

lemma coordBound (x y : ℍ) (h : ‖x‖^2 + ‖y‖^2 = 1) : ‖z x y‖ ≤ 1 := by
  simp only [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def'] at h
  simp only [Prod.norm_def,max_le_iff]
  have bound (w : ℂ) (hw : w.re^2 + w.im^2 ≤ 1) : ‖w‖ ≤ 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq] at hw
    nlinarith
  refine ⟨bound _ ?_,bound _ ?_,bound _ ?_,bound _ ?_⟩ <;>
    simp [z,coords] <;>
    nlinarith [sq_nonneg x.re,sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK,
      sq_nonneg y.re,sq_nonneg y.imI,sq_nonneg y.imJ,sq_nonneg y.imK]

lemma blockFormula (x y : ℍ) (h : ‖x‖^2 + ‖y‖^2 = 1) (v : block false) :
    convertBlock true (seamMap x y h v) =
    (fourOp (finitePt (z x y))).u (convertBlock false v) := by
  change readBlock true (RealSymbolSpec.twist (D x y v.val)) =
    (fourOp (finitePt (z x y))).u (readBlock false (RealSymbolSpec.twist v.val))
  have hv : parity v.val = v.val := by
    simpa [RealSymbolSpec.sign] using (show parity v.val = RealSymbolSpec.sign false • v.val from v.property)
  have e := (algebra.2.2 x y (RealSymbolSpec.twist v.val)).2.2.2
  rw [(algebra.2.1 _).1,(algebra.2.1 _).2.2,hv] at e
  rw [fourFormula _ (coordBound x y h),e]

lemma projectTriple : Restricts transported original proj (fun _ h => h) := by
  refine ⟨isoSymm (bundleIso false),isoSymm (bundleIso true),?_⟩
  intro p v
  apply (changeBlock true p.val.1).injective
  let w := (changeBlock false p.val.1).symm v
  change changeBlock true p.val.1 ((changeBlock true p.val.1).symm (transported.a.e p v)) =
    changeBlock true p.val.1 (original.a.e ⟨p.val.2,p.property⟩ w)
  erw [LinearEquiv.apply_symm_apply]
  have he : changeBlock true p.val.1 (original.a.e ⟨p.val.2,p.property⟩ w) =
      transported.a.e p (changeBlock false p.val.1 w) :=
    Subtype.ext (U_D p.val.1 p.val.2.val.1 p.val.2.val.2 w.val)
  erw [he,show changeBlock false p.val.1 w = v from LinearEquiv.apply_symm_apply _ _]

lemma cubeTriple :
    ∃ d : Triple outer, Restricts transported d toCube toOuter ∧
      ofBundle _ d.E - ofBundle _ d.F = cartClass := by
  obtain ⟨E,F,m,n,e,f,he,hu,_⟩ := compactModel
  have hb (p) (hp : p ∈ outer.set) : Function.Bijective (m.m p) := by
    have hh : p ≠ C₀ := fun eq => centerInside (eq ▸ hp)
    have eq : ⇑(m.m p) = f.e p ∘ (fourOp p).u ∘ (e.e p).symm := by
      funext v
      simp only [Function.comp_apply,← hu,LinearEquiv.apply_symm_apply]
    rw [eq]
    exact (f.e p).bijective.comp ((fourBij p hh).comp (e.e p).symm.bijective)
  refine ⟨Products.seamOn outer m hb,⟨localIso e false,localIso f true,?_⟩,he⟩
  intro p v
  let x := p.val.2.val.1
  let y := p.val.1.val * p.val.2.val.2
  have hr : ‖x‖^2 + ‖y‖^2 = 1 := by
    unfold y
    rw [norm_mul,p.val.1.property,one_mul]
    exact p.property
  change f.e (toCube.f p.val) (convertBlock true (seamMap x y hr v)) =
    m.m _ (e.e (toCube.f p.val) (convertBlock false v))
  erw [hu,blockFormula]
  rfl

def projOK : MapsTo proj.f rimA.set rim.set := fun _ h => h

lemma compareMaps (f : Map (times antipodal eight.action) smashFour.action)
    (fi : ∀ s : A, f.f (s,(∞ : OnePoint W)) = smashFour.base.point)
    (ff : ∀ (s : A) (p : W), f.f (s,(↑p : OnePoint W)) = inc (twistPt s p))
    (k : Arrow smashFour (quotient outer))
    (hk : ∀ p, k.f (crushFour.f p) = (collapseMap outer).f p)
    (u : Arrow (quotient rimA) (quotient rim))
    (hu : ∀ x, u.f ((collapseMap rimA).f x) = (collapseMap rim).f (proj.f x))
    (v : Arrow (quotient rimA) (quotient outer))
    (hv : ∀ x, v.f ((collapseMap rimA).f x) = (collapseMap outer).f (toCube.f x)) :
    ∃ (l : Arrow eight (quotient rim))
      (r : Map (times antipodal eight.action) (quotient rimA).action),
      (∀ x, l.f (pr₂.f x) = u.f (r.f x)) ∧ ∀ x, k.f (f.f x) = v.f (r.f x) := by
  have inj : Function.Injective ballIn.f := fun _ _ h => Subtype.ext (OnePoint.coe_injective h)
  obtain ⟨l,hl,lo⟩ := pinch rim ballIn inj ballOpen
  obtain ⟨r,hr,ro⟩ := pinch rimA familyIn
    (fun _ _ h => Prod.ext (congrArg (fun y : A × eight.base => y.1) h) (inj (congrArg Prod.snd h))) familyOpen
  have lp : l.f eight.base.point = (quotient rim).base.point := by
    apply lo
    rintro ⟨p,_,e⟩
    exact OnePoint.coe_ne_infty p.val e
  have outside (s : A) (x : eight.base) (h : x ∉ ballIn.f '' rim.setᶜ) :
      r.f (s,x) = (quotient rimA).base.point := by
    apply ro
    rintro ⟨p,hp,e⟩
    exact h ⟨p.2,hp,congrArg Prod.snd e⟩
  refine ⟨⟨l,lp⟩,r,?_,?_⟩
  · rintro ⟨s,x⟩
    change l.f x = u.f (r.f (s,x))
    by_cases h : x ∈ ballIn.f '' rim.setᶜ
    · obtain ⟨p,_,rfl⟩ := h
      exact (hl p).trans ((hu (s,p)).symm.trans (congrArg u.f (hr (s,p)).symm))
    rw [lo x h,outside s x h,u.pt]
  rintro ⟨s,x⟩
  by_cases h : x ∈ ballIn.f '' rim.setᶜ
  · obtain ⟨p,_,rfl⟩ := h
    exact (congrArg k.f (ff s p.val)).trans ((hk (toCube.f (s,p))).trans
      ((hv (s,p)).symm.trans (congrArg v.f (hr (s,p)).symm)))
  rw [outside s x h,v.pt]
  change OnePoint W at x
  induction x using OnePoint.rec with
  | infty => rw [fi,k.pt]
  | coe p =>
    rw [ff]
    refine (hk (finitePt (coordMap (twistPt s p)))).trans (collapse_eq outer ⟨_,?_⟩)
    rintro ⟨w,hw,e⟩
    have he : w = twistPt s p := incEmb.injective e
    subst w
    have hi : p ∈ inner := by simpa [inner,twistPt,norm_mul,s.property] using hw
    let b : Ball := ⟨p,(show ‖p.1‖^2 + ‖p.2‖^2 < 1 from hi).le⟩
    exact h ⟨b,(inside_iff b).mpr hi,rfl⟩

lemma pullSquare {X Y Z T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {s : Action X} {t : Action Y} {a : Action Z} {b : Action T}
    (i : Map s t) (j : Map t b) (k : Map s a) (l : Map a b)
    (h : ∀ x, j.f (i.f x) = l.f (k.f x)) (z : KR0 b) :
    pullKR i (pullKR j z) = pullKR k (pullKR l z) :=
  (pull_comp i j (compose l k) h z).trans (pull_comp k l (compose l k) (fun _ => rfl) z).symm

lemma coefficient (z : reduced smashFour)
    (hi : Function.Injective (fun u : reduced smashFour => pullKR crushFour u.val))
    (hz : pullKR crushFour z.val = cartClass) :
    ∃ (c : reduced eight) (f : Map (times antipodal eight.action) smashFour.action),
      (∀ s : A, f.f (s,(∞ : OnePoint W)) = smashFour.base.point) ∧
      (∀ (s : A) (p : W), f.f (s,(↑p : OnePoint W)) = inc (twistPt s p)) ∧
      pullKR pr₂ c.val = pullKR f z.val := by
  letI := quotient_compact rim
  letI := quotient_haus rim
  letI := quotient_compact outer
  letI := quotient_haus outer
  obtain ⟨b⟩ := gluingCore rim
  obtain ⟨a⟩ := gluingCore rimA
  obtain ⟨c⟩ := gluingCore outer
  obtain ⟨d,hd,he⟩ := cubeTriple
  obtain ⟨k,hk⟩ := crushFactor
  obtain ⟨g,hg⟩ := induces k
  have eg : g (c.cl d) = z := by
    apply hi
    change pullKR crushFour (g (c.cl d)).val = pullKR crushFour z.val
    obtain ⟨G,n,hD,hG⟩ := (c.descent d _).mp rfl
    rw [induced_val hg,pull_comp crushFour k.toMap (collapseMap outer) hk,hG,
      descent_forget d hD,forget,he,hz]
  obtain ⟨u,hu⟩ := descendMap rimA rim proj projOK
  obtain ⟨v,hv⟩ := descendMap rimA outer toCube toOuter
  obtain ⟨f,fi,ff⟩ := rotationMap
  obtain ⟨l,r,hl,hr⟩ := compareMaps f fi ff k hk u hu v hv
  obtain ⟨m,hm⟩ := induces l
  refine ⟨m (b.cl original),f,fi,ff,?_⟩
  rw [← eg,induced_val hg,induced_val hm,pullSquare pr₂ l.toMap r u.toMap hl,
    pullSquare f k.toMap r v.toMap hr,← naturalClass a b projectTriple u hu,
    ← naturalClass a c hd v hv]

theorem result : EightCoefficientSpec.result := by
  obtain ⟨a₁,h₁⟩ := step balancedSphere
  obtain ⟨a₂,h₂⟩ := step (smash balancedSphere)
  obtain ⟨a₃,h₃⟩ := step (smash (smash balancedSphere))
  have hi : Function.Injective (fun u : reduced smashFour => pullKR crushFour u.val) :=
    detect _ h₃ _ (detect _ h₂ _ (Balanced.pull_inj balancedSphere))
  have hz : pullKR crushFour (a₃ (a₂ (a₁ b))).val = cartClass := by
    unfold crushFour
    rw [nextFormula _ h₃,nextFormula _ h₂,stepFormula _ h₁]
    rfl
  obtain ⟨c,f,fi,ff,h⟩ := coefficient _ hi hz
  exact ⟨c,a₁,a₂,a₃,h₁,h₂,h₃,realize _ hi hz,f,_,_,fi,fun s x y => ff s (x,y),
    pulls _,pulls _,h⟩

end IndexGeometry.TOP05.EightCoefficient
