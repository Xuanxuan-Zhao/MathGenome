import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.TypeSplitting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CentralTypes
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C06
open IndexGeometry.AN10.Star Projections
open private under under' mkUnder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
open private diffUnder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Comparison
open private cutUnder complement from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CentralTypes
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {p q r : Operator H}

set_option backward.isDefEq.respectTransparency false

private lemma belowTrans (a : subprojection H M p q) (b : subprojection H M q r) :
    subprojection H M p r := ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩

private lemma disjointPieces (hp : isProjection H M p) (hc : p ∈ commutant H M)
    (hq : isProjection H M q)
    (h : ∀ r, subprojection H M r p → subprojection H M r q → r ≠ 0 → False) :
    p * q = 0 := by
  have b := cutUnder hp hc hq
  exact by_contra (h _ (mkUnder hp b.1 (by rw [← mul_assoc,hp.2.2])) b)

private lemma firstLast {a b c d e f : Operator H}
    (h : Spec.splitting H M (a,b,c)) (k : Spec.splitting H M (d,e,f)) :
    a * d = a ∧ c * f = c := by
  obtain ⟨ha,_,hc,ca,_,cc,_⟩ := h
  obtain ⟨hd,he,hf,_,_,_,_,_,_,total⟩ := k
  obtain ⟨_,_,_,_,_,_,_,_,_,af,_⟩ := projectionLaws H M
  have ae := disjointPieces ha.1 ca he.1 (by
    intro x hx hy hn
    obtain ⟨y,byx,yn,ab⟩ := ha.2 x hx hn
    exact (he.2 y (belowTrans byx hy) yn).1 ab)
  have au := disjointPieces ha.1 ca hf.1 (by
    intro x hx hy hn
    obtain ⟨y,byx,yn,ab⟩ := ha.2 x hx hn
    exact hf.2 y (belowTrans byx hy) yn (af y ab))
  have cd := disjointPieces hc.1 cc hd.1 (by
    intro x hx hy hn
    obtain ⟨y,byx,yn,ab⟩ := hd.2 x hy hn
    exact hc.2 y (belowTrans byx hx) yn (af y ab))
  have ce := disjointPieces hc.1 cc he.1 (by
    intro x hx hy hn
    obtain ⟨y,byx,yn,fi⟩ := (he.2 x hy hn).2
    exact hc.2 y (belowTrans byx hx) yn fi)
  constructor
  · simpa only [mul_add,ae,au,add_zero,mul_one] using congrArg (a * ·) total
  · simpa only [mul_add,cd,ce,zero_add,mul_one] using congrArg (c * ·) total

private lemma uniqueSplit {x y} (h : Spec.splitting H M x) (k : Spec.splitting H M y) :
    x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  obtain ⟨ad,cf⟩ := firstLast h k
  obtain ⟨da,fc⟩ := firstLast k h
  obtain ⟨_,_,_,ca,_,cc,_,_,_,s⟩ := h
  obtain ⟨hd,_,hf,_,_,_,_,_,_,t⟩ := k
  have eq : a = d := ad.symm.trans ((ca d hd.1.1).trans da)
  have eq' : c = f := cf.symm.trans ((cc f hf.1.1).trans fc)
  subst d f
  have be := add_left_cancel (add_right_cancel (s.trans t.symm))
  rw [be]

private lemma outside (h : subprojection H M p q) (a : subprojection H M r p)
    (b : subprojection H M r (q - p)) : r = 0 := by
  have e : p * r = 0 := by
    rw [← under b, ← mul_assoc,mul_sub,under' h,h.1.2.2,sub_self,zero_mul]
  exact (under a).symm.trans e

theorem typeSplitting : Spec.typeSplitting.{u} := by
  intro H _ _ _ M hm
  obtain ⟨⟨a,ha,ca,ua,_,da,_⟩,⟨s,hs,cs,us,_,ds,ms⟩⟩ := CentralTypes.centralRegions H M hm
  obtain ⟨_,_,_,_,_,_,_,_,_,af,_⟩ := projectionLaws H M
  have h := ms a ha ca (by
    intro p hp hn
    obtain ⟨q,hq,qn,ab⟩ := da p hp hn
    exact ⟨q,hq,qn,af q ab⟩)
  have b := diffUnder h
  have one : isProjection H M 1 := ⟨M.one_mem,star_one _,one_mul _⟩
  have top := mkUnder one hs (one_mul _)
  obtain ⟨hc,cc⟩ := complement hs cs
  have cb : s - a ∈ commutant H M := by
    intro x hx
    rw [sub_mul,mul_sub,cs x hx,ca x hx]
  have split : Spec.splitting H M (a,s-a,1-s) := by
    refine ⟨⟨ha,da⟩,⟨b.1,?_⟩,⟨hc,?_⟩,ca,cb,cc,?_,?_,?_,?_⟩
    · intro p hp hn
      refine ⟨fun ab => hn (outside h ?_ hp), ds p (belowTrans hp b) hn⟩
      exact belowTrans (supportLeast H M hm p hp.1).1 (ua p ab)
    · intro p hp hn fi
      exact hn (outside top (belowTrans (supportLeast H M hm p hp.1).1 (us p fi)) hp)
    · rw [mul_sub,under' h,ha.2.2,sub_self]
    · rw [mul_sub,mul_one,under' h,sub_self]
    · rw [mul_sub,mul_one,under' b,sub_self]
    · rw [add_sub_cancel,add_sub_cancel]
  exact ⟨_,split,fun _ k => uniqueSplit k split⟩

private lemma fullSupport (hm : isFactor H M) (hp : isProjection H M p) (hn : p ≠ 0) :
    centralSupport H M p = 1 := by
  obtain ⟨h,hc,_⟩ := supportLeast H M hm.1 p hp
  have mem : centralSupport H M p ∈ (M : Set (Operator H)) ∩ commutant H M :=
    ⟨h.2.1.1,hc⟩
  rw [hm.2.2] at mem
  obtain ⟨a,ha⟩ := mem
  change a • (1 : Operator H) = centralSupport H M p at ha
  have e : centralSupport H M p * p = p := under h
  rw [← ha,smul_mul_assoc,one_mul] at e
  have eq : a = 1 := smul_left_injective ℂ hn (e.trans (one_smul ℂ p).symm)
  rw [← ha,eq,one_smul]

private lemma abelianMinimal (hm : isFactor H M) (hp : isAbelian H M p) (hn : p ≠ 0) :
    isMinimal H M p := by
  refine ⟨hp.1,hn,?_⟩
  intro q h
  by_cases n : q = 0
  · exact Or.inl n
  right
  have eq : q * centralSupport H M q = p * centralSupport H M q := by
    apply eq_on_centralSupport
    intro x hx
    have cq : q ∈ corner H M p := ⟨h.1.1, by rw [under h,under' h]⟩
    have cx : p * x * q ∈ corner H M p := by
      refine ⟨M.mul_mem (M.mul_mem hp.1.1 hx) h.1.1,?_⟩
      rw [← mul_assoc p (p*x),← mul_assoc p p,hp.1.2.2,mul_assoc (p*x),under' h]
    have comm := hp.2 q cq _ cx
    rw [← mul_assoc q,← mul_assoc q,under' h,mul_assoc (p*x),h.1.2.2] at comm
    simpa only [mul_assoc] using comm
  rwa [fullSupport hm h.1 n,mul_one,mul_one] at eq

theorem factorTypes : Spec.factorTypes.{u} := by
  intro H _ _ _ M hm
  constructor
  · constructor
    · intro ht
      obtain ⟨p,_,hn,ab⟩ := ht.2.2 1 (mkUnder ht.2.1 ht.2.1 (one_mul _)) hm.2.1
      exact ⟨p,abelianMinimal hm ab hn⟩
    · rintro ⟨p,hp⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,_,mc⟩ := projectionLaws H M
      have ab : isAbelian H M p := by
        refine ⟨hp.1,?_⟩
        intro x hx y hy
        rw [mc hm.1 p hp] at hx hy
        obtain ⟨a,rfl⟩ := hx
        obtain ⟨b,rfl⟩ := hy
        rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm]
      obtain ⟨⟨z,hz,_,ub,_,dense,_⟩,_⟩ := CentralTypes.centralRegions H M hm.1
      have eq : z * centralSupport H M p = centralSupport H M p := under (ub p ab)
      rw [fullSupport hm hp.1 hp.2.1,mul_one] at eq
      subst z
      exact ⟨hm.1,hz,dense⟩
  · intro ht
    refine ⟨⟨fun h => h.2.2,fun h => ⟨hm,ht,h⟩⟩,
      ⟨fun h => h.2.2,fun h => ⟨hm,ht,h⟩⟩,?_⟩
    exact (em (isFinite H M 1)).imp (fun h => ⟨hm,ht,h⟩) (fun h => ⟨hm,ht,h⟩)

end IndexGeometry.AN10.C06
