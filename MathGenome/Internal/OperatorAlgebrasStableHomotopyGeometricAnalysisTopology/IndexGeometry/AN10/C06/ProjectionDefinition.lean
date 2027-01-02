import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.ProjectionDefinition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Projections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone

noncomputable section
namespace IndexGeometry.AN10.C06
open IndexGeometry.AN10.Star Projections
universe u

abbrev equivalent : Projections.Spec.Binary.{u} := Projections.equivalent
abbrev subequivalent : Projections.Spec.Binary.{u} := Projections.subequivalent
abbrev isFinite : Projections.Spec.Unary.{u} := Projections.isFinite
abbrev isMinimal : Projections.Spec.Unary.{u} := Projections.isMinimal
abbrev isAbelian : Projections.Spec.Unary.{u} := Projections.isAbelian
abbrev isFactor : Projections.Spec.AlgebraPredicate.{u} := Projections.isFactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {p q r v w x y : Operator H}

private theorem supports (h : isProjection H M p) (a : star v * v = p) :
    v * p = v := by
  apply sub_eq_zero.mp
  apply star_mul_self_eq_zero.mp
  rw [star_sub,star_mul,h.2.1,sub_mul, mul_assoc p, mul_sub (star v), ← mul_assoc,a,h.2.2,sub_self,mul_zero,sub_zero]

private theorem under (h : subprojection H M q p) : p * q = q := by
  ext z
  obtain ⟨t, ht⟩ := h.2.2 (show q z ∈ Set.range (fun x => q x) from ⟨z,rfl⟩)
  change p t = q z at ht
  change p (q z) = q z
  rw [← ht]
  exact DFunLike.congr_fun h.2.1.2.2 t

private theorem under' (h : subprojection H M q p) : q * p = q := by
  simpa only [star_mul,h.1.2.1,h.2.1.2.1] using congrArg star (under h)

private theorem mkUnder (hp : isProjection H M p) (hq : isProjection H M q)
    (e : p * q = q) : subprojection H M q p := by
  refine ⟨hq,hp,?_⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨q t, DFunLike.congr_fun e t⟩

private theorem side (hp : isProjection H M p) (hx : x ∈ corner H M p) :
    p * x = x ∧ x * p = x := by
  have e : p * x * p = x := hx.2
  constructor
  · calc
      _ = p * (p * x * p) := congrArg (p * ·) e.symm
      _ = x := by rw [← mul_assoc, ← mul_assoc, hp.2.2, e]
  · calc
      _ = p * x * p * p := congrArg (· * p) e.symm
      _ = x := by rw [mul_assoc, hp.2.2, e]

open ExpandedFA.SpectralMeasure

private structure Link (M : StarSubalgebra ℂ (Operator H)) (p q v : Operator H) : Prop where
  src : isProjection H M p
  dst : isProjection H M q
  mem : v ∈ M
  ini : star v * v = p
  fin : v * star v = q

namespace Link
private theorem rev (a : Link M p q v) : Link M q p (star v) :=
  ⟨a.dst,a.src,M.star_mem' a.mem,by rw [star_star,a.fin],by rw [star_star,a.ini]⟩

private theorem right (a : Link M p q v) : v * p = v := supports a.src a.ini
private theorem left (a : Link M p q v) : q * v = v := by
  rw [← a.fin,mul_assoc,a.ini,a.right]

private theorem comp (a : Link M p q v) (b : Link M q r w) : Link M p r (w * v) :=
  ⟨a.src,b.dst,M.mul_mem b.mem a.mem,by
    rw [star_mul,mul_assoc,← mul_assoc (star w),b.ini,a.left,a.ini],by
    rw [star_mul,← mul_assoc,mul_assoc w v,a.fin,b.right,b.fin]⟩

private theorem maps (a : Link M p q v) (hx : x ∈ corner H M p) :
    v * x * star v ∈ corner H M q := by
  refine ⟨M.mul_mem (M.mul_mem a.mem hx.1) (M.star_mem' a.mem),?_⟩
  rw [← mul_assoc,← mul_assoc,a.left,mul_assoc _ (star v),a.rev.right]

private theorem back (a : Link M p q v) (hx : x ∈ corner H M p) :
    star v * (v * x * star v) * v = x := by
  rw [← mul_assoc,← mul_assoc,a.ini,mul_assoc _ (star v),a.ini,hx.2]

private theorem onto (a : Link M p q v) :
    Set.BijOn (fun x => v * x * star v) (corner H M p) (corner H M q) := by
  refine ⟨fun _ hx => a.maps hx,?_,?_⟩
  · intro x hx y hy e
    exact (a.back hx).symm.trans ((congrArg (fun t => star v * t * v) e).trans (a.back hy))
  · intro y hy
    have h := a.rev.maps hy
    have e := a.rev.back hy
    rw [star_star] at h e
    exact ⟨_,h,e⟩

private theorem prod (a : Link M p q v) (hy : y ∈ corner H M p) (x : Operator H) :
    v * (x * y) * star v = v * x * star v * (v * y * star v) := by
  simp only [mul_assoc]
  rw [← mul_assoc (star v) v,a.ini,← mul_assoc p y,(side a.src hy).1]

private theorem ab (a : Link M p q v) (hp : isAbelian H M p) : isAbelian H M q := by
  refine ⟨a.dst,?_⟩
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := a.onto.2.2 hx
  obtain ⟨t,ht,rfl⟩ := a.onto.2.2 hy
  exact (a.prod ht s).symm.trans (by rw [hp.2 s hs t ht]; exact a.prod hs t)

end Link

private theorem restrictCorner (h : subprojection H M q p) (hx : x ∈ corner H M q) :
    x ∈ corner H M p := by
  refine ⟨hx.1,?_⟩
  calc
    _ = p * (q * x * q) * p := by rw [hx.2]
    _ = x := by rw [← mul_assoc,← mul_assoc,under h,mul_assoc _ q p,under' h,hx.2]

private theorem Link.inside (a : Link M p q v) (h : subprojection H M q p) :
    v ∈ corner H M p := by
  refine ⟨a.mem,?_⟩
  rw [mul_assoc,a.right,← a.left,← mul_assoc,under h]

private theorem finiteTest (hp : isFinite H M p) (hv : v ∈ corner H M p)
    (hi : star v * v = p) : v * star v = p := by
  have hq : isProjection H M (v * star v) :=
    ⟨M.mul_mem hv.1 (M.star_mem' hv.1),by rw [star_mul,star_star],by
      rw [← mul_assoc, mul_assoc v (star v),hi,(side hp.1 hv).2]⟩
  exact hp.2 _ (mkUnder hp.1 hq (by rw [← mul_assoc,(side hp.1 hv).1]))
    ⟨hp.1,hq,v,hv.1,hi,rfl⟩

private theorem Link.finite (a : Link M p q v) (hp : isFinite H M p) : isFinite H M q := by
  refine ⟨a.dst,?_⟩
  rintro r h ⟨hq,hr,w,hw,i,j⟩
  have b : Link M q r w := ⟨hq,hr,hw,i,j⟩
  have hwq := b.inside h
  have ht := a.rev.maps hwq
  rw [star_star] at ht
  have hs : star (star v * w * v) = star v * star w * v := by
    rw [star_mul,star_mul,star_star,← mul_assoc]
  have hi : star (star v * w * v) * (star v * w * v) = p := by
    have e := a.rev.prod hwq (star w)
    rw [star_star,i,a.rev.right,a.ini] at e
    rw [hs,e]
  have he := finiteTest hp ht hi
  rw [hs] at he
  have hsw : star w ∈ corner H M q := by
    refine ⟨M.star_mem' hw,?_⟩
    simpa only [star_mul,hq.2.1,← mul_assoc] using congrArg star
      (show q * w * q = w from hwq.2)
  have e := a.rev.prod hsw w
  rw [star_star,j,he] at e
  have hrq : r ∈ corner H M q := ⟨hr.1,by rw [under h,under' h]⟩
  have t := a.rev.back hrq
  rw [star_star,e,a.right,a.fin] at t
  exact t.symm

private theorem hereditary (h : subprojection H M q p) (hp : isFinite H M p) :
    isFinite H M q := by
  refine ⟨h.1,?_⟩
  rintro r hr ⟨hq,hr',v,hv,i,j⟩
  have a : Link M q r v := ⟨hq,hr',hv,i,j⟩
  have h1 := side hq (a.inside hr)
  have h2 := side hp.1 (restrictCorner h (a.inside hr))
  let d := p - q
  have sd : star d = d := by simp only [d,star_sub,hp.1.2.1,hq.2.1]
  have dd : d * d = d := by
    unfold d
    rw [sub_mul,mul_sub,mul_sub,hp.1.2.2,under h,under' h,hq.2.2,sub_self,sub_zero]
  have dv : d * v = 0 := by unfold d; rw [sub_mul,h2.1,h1.1,sub_self]
  have vd : v * d = 0 := by unfold d; rw [mul_sub,h2.2,h1.2,sub_self]
  have ds : d * star v = 0 := by simpa only [star_mul,sd,star_zero] using congrArg star vd
  have sv : star v * d = 0 := by simpa only [star_mul,sd,star_zero] using congrArg star dv
  have hc : v + d ∈ corner H M p := by
    refine ⟨M.add_mem hv (M.sub_mem hp.1.1 hq.1),?_⟩
    unfold d
    rw [mul_add,mul_sub,hp.1.2.2,under h,h2.1,add_mul,sub_mul,hp.1.2.2,under' h,h2.2]
  have e := finiteTest hp hc (by
    rw [star_add,sd,add_mul,mul_add,mul_add,i,sv,dv,dd,add_zero,zero_add,add_comm,sub_add_cancel])
  rw [star_add,sd,add_mul,mul_add,mul_add,j,vd,ds,dd,add_zero,zero_add] at e
  exact add_right_cancel (e.trans (show q + d = p by unfold d; rw [add_comm,sub_add_cancel]).symm)

private theorem scalarSelfAdjoint (hm : C05.Spec.isVonNeumann H M)
    (hp : isMinimal H M p) (hx : x ∈ corner H M p) (hs : IsSelfAdjoint x) :
    x ∈ Submodule.span ℂ ({p} : Set (Operator H)) := by
  classical
  let L := Submodule.span ℂ ({p} : Set (Operator H))
  have hl : p ∈ L := Submodule.subset_span (Set.mem_singleton p)
  obtain ⟨⟨E,hE⟩,hmE⟩ := C05.orderLimitsAndSpectralProjections.{u,0}.2.1 H M hm x hx.1 hs
  have hpx : Commute p x := (side hp.1 hx).1.trans (side hp.1 hx).2.symm
  have cut : ∀ B, MeasurableSet B → p * E B ∈ L := by
    intro B hB
    have c := (NormalSpectral.spectral_commutation hs.isStarNormal E hE p hpx
      (by rw [hs.star_eq]; exact hpx) B hB).eq
    have he : isProjection H M (p * E B) := by
      refine ⟨M.mul_mem hp.1.1 (hmE E hE B hB),?_,?_⟩
      · rw [star_mul,hp.1.2.1,(E.selfAdjoint B hB).star_eq,c]
      · rw [← mul_assoc,mul_assoc p (E B),← c,← mul_assoc,hp.1.2.2,
          mul_assoc,E.idempotent B hB]
    rcases hp.2.2 _ (mkUnder hp.1 he (by rw [← mul_assoc,hp.1.2.2])) with e|e
    · rw [e]; exact L.zero_mem
    · rw [e]; exact hl
  let f := (ContinuousMap.id ℂ).restrict (spectrum ℂ x)
  have hf := NormalPVM.continuous_bounded f
  obtain ⟨a,ha⟩ := exists_uniform_simple_approx f hf
  have ht := (E.spectralIntegral_tendsto f hf a ha).const_mul p
  have he : E.spectralIntegral f = x := NormalPVM.continuousIntegral_coordinate E hE
  rw [he,(side hp.1 hx).1] at ht
  apply L.closed_of_finiteDimensional.mem_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro n
  change p * (∑ c ∈ (a n).range, c • E (a n ⁻¹' {c})) ∈ L
  rw [Finset.mul_sum]
  refine L.sum_mem fun c _ => ?_
  rw [mul_smul_comm]
  exact L.smul_mem c (cut _ ((a n).measurableSet_fiber c))

private theorem minimalCorner (hm : C05.Spec.isVonNeumann H M)
    (hp : isMinimal H M p) : corner H M p = Set.range (fun c : ℂ => c • p) := by
  ext x
  constructor
  · intro hx
    have h : p * x * p = x := hx.2
    have h' : p * star x * p = star x := by
      simpa only [star_mul,hp.1.2.1,← mul_assoc] using congrArg star h
    have a := scalarSelfAdjoint hm hp (x := x + star x)
      ⟨M.add_mem hx.1 (M.star_mem' hx.1),by rw [mul_add,add_mul,h,h']⟩
      (by show star _ = _; rw [star_add,star_star,add_comm])
    have b := scalarSelfAdjoint hm hp (x := Complex.I • (x - star x))
      ⟨M.smul_mem (M.sub_mem hx.1 (M.star_mem' hx.1)) Complex.I,by
        rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h,h']⟩
      (by show star _ = _; rw [star_smul,star_sub,star_star,Complex.star_def,
          Complex.conj_I,neg_smul,← smul_neg,neg_sub])
    let L := Submodule.span ℂ ({p} : Set (Operator H))
    have t := L.smul_mem (-Complex.I) b
    rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at t
    have s := L.add_mem a t
    rw [add_add_sub_cancel,← two_smul ℂ x] at s
    have z := L.smul_mem (2 : ℂ)⁻¹ s
    rw [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at z
    exact Submodule.mem_span_singleton.mp z
  · rintro ⟨c,rfl⟩
    exact ⟨M.smul_mem hp.1.1 c,by
      rw [mul_smul_comm,smul_mul_assoc,hp.1.2.2,hp.1.2.2]⟩

theorem projectionLaws : Spec.projectionLaws.{u} := by
  intro H _ _ _ M
  refine ⟨?_,?_,?_,?_,?_,fun _ _ h hp => hereditary h hp,?_,?_,?_,?_,
    fun hm _ hp => minimalCorner hm hp⟩
  · intro p hp
    exact ⟨hp,hp,p,hp.1,by rw [hp.2.1,hp.2.2],by rw [hp.2.1,hp.2.2]⟩
  · rintro p q ⟨hp,hq,v,hv,i,j⟩
    have a : Link M p q v := ⟨hp,hq,hv,i,j⟩
    exact ⟨hq,hp,star v,a.rev.mem,a.rev.ini,a.rev.fin⟩
  · rintro p q r ⟨hp,hq,v,hv,i,j⟩ ⟨_,hr,w,hw,k,l⟩
    have a : Link M p q v := ⟨hp,hq,hv,i,j⟩
    have b := a.comp (w := w) (r := r) ⟨hq,hr,hw,k,l⟩
    exact ⟨hp,hr,_,b.mem,b.ini,b.fin⟩
  · intro p q v hp hq hv i j
    have a : Link M p q v := ⟨hp,hq,hv,i,j⟩
    refine ⟨a.onto,?_,?_,?_,?_,fun x _ _ hy => a.prod hy x⟩
    · exact (congrArg (· * star v) a.right).trans j
    · intro x y; dsimp; rw [mul_add,add_mul]
    · intro c x; dsimp; rw [mul_smul_comm,smul_mul_assoc]
    · intro x; dsimp; rw [star_mul,star_star,star_mul,mul_assoc]
  · rintro p q ⟨hp,hq,v,hv,i,j⟩
    have a : Link M p q v := ⟨hp,hq,hv,i,j⟩
    exact ⟨a.finite,a.rev.finite⟩
  · rintro p q ⟨hp,hq,v,hv,i,j⟩
    have a : Link M p q v := ⟨hp,hq,hv,i,j⟩
    exact ⟨a.ab,a.rev.ab⟩
  · intro p q h hp
    exact ⟨h.1,fun x hx y hy => hp.2 x (restrictCorner h hx) y (restrictCorner h hy)⟩
  · refine ⟨⟨M.zero_mem,star_zero _,zero_mul _⟩,?_⟩
    intro x hx y _
    have e : 0 * x * 0 = x := hx.2
    rw [zero_mul,zero_mul] at e
    rw [← e,zero_mul,mul_zero]
  · intro p hp
    refine ⟨hp.1,?_⟩
    rintro q h ⟨_,hq,v,hv,i,j⟩
    have a : Link M p q v := ⟨hp.1,hq,hv,i,j⟩
    have hvp := a.inside h
    have hs : star v ∈ corner H M p := by
      refine ⟨M.star_mem' hv,?_⟩
      simpa only [star_mul,hp.1.2.1,← mul_assoc] using congrArg star
        (show p * v * p = v from hvp.2)
    exact j.symm.trans ((hp.2 v hvp _ hs).trans i)

end IndexGeometry.AN10.C06
