import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GoodSupport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.StrictGenerators
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.UniformColumns
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MinorSupport

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19
open AnalyticSpec OperatorSpec FiltrationSpec StrictSpec Columns GoodSpec Relations
attribute [local instance] holomorphicCommRing
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

namespace GoodProof
variable {X : TopCat.{u}} {A : ComplexAtlas X} {O : HolomorphicRingSheaf A}
  {M : Modules (operatorSheaf O)} {U V W B : Opens X} {n r m : ℕ}
  {s : Fin r → Sections M U} {d : Fin r → ℤ} {e : coordinateChart A n}
  {q : Fin m → ℤ} {c : Fin m → Vec O V r} {a : Fin m → Fin r → polynomialOn O n V}
  {F : Pieces O M}

lemma sumEq (c : Fin m → Vec O V r) (b : Vec O V m) :
    comb O c b = ∑ j, (b j : Scalars (operatorSheaf O) V) •
      (c j : Fin r → Scalars (operatorSheaf O) V) := by
  funext i
  rw [Finset.sum_apply]
  rfl

lemma combKer {l : V ≤ U} (hc : ∀ j, c j ∈ FourVolumes.AN05.relations M s l)
    (w : W ≤ V) (b : Vec O W m) :
    familyMap M s (w.trans l) (comb O (res O w ∘ c) b) = 0 := by
  erw [sumEq,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  refine (map_smul (familyMap M s (w.trans l)) (show Scalars (operatorSheaf O) W from b j) (restrictTuple (operatorSheaf O) w (c j))).trans ?_
  have H : familyMap M s l (c j) = 0 := hc j
  have E := familyMap_restrict M s l w (c j)
  rw [H,StrictProof.rz] at E
  exact (congrArg (fun t : Sections M W => (show Scalars (operatorSheaf O) W from b j) • t)
    E.symm).trans (smul_zero _)

def kernelSpans (M : Modules (operatorSheaf O)) (s : Fin r → Sections M U)
    (l : V ≤ U) (d : Fin r → ℤ) (q : Fin m → ℤ) (c : Fin m → Vec O V r) : Prop :=
  ∀ (W : Opens X) (w : W ≤ V) (y : X), y ∈ W → ∀ (k : ℤ) (P : Vec O W r),
    P ∈ FourVolumes.AN05.relations M s (w.trans l) → ord O d k P →
    ∃ (T : Opens X) (t : T ≤ W), y ∈ T ∧ ∃ f : Vec O T m, ord O q k f ∧
      comb O (res O (t.trans w) ∘ c) f = res O t P

lemma columnsForKernel (hM : coherent M) (s : Fin r → Sections M U) (d : Fin r → ℤ)
    {x : X} (hx : x ∈ U) (he : x ∈ chartDomain e) :
    ∃ (V : Opens X) (l : V ≤ U), x ∈ V ∧ V ≤ chartDomain e ∧
    ∃ (m : ℕ) (q : Fin m → ℤ) (c : Fin m → Vec O V r),
      (∀ j, c j ∈ FourVolumes.AN05.relations M s l ∧ ord O d (q j) (c j)) ∧
      kernelSpans M s l d q c := by
  obtain ⟨D,i,hd,p,R,H⟩ := hM.2 U r s x hx
  let b : Fin p → Vec O D r := fun j => (R j).val
  obtain ⟨L,l,hl,t,ht⟩ := bounds O d b x hd
  let Z := L ⊓ chartDomain e
  have z : Z ≤ L := inf_le_left
  have ze : Z ≤ chartDomain e := inf_le_right
  let a := res O (z.trans l) ∘ b
  have ha (j) : ord O d (t j) (a j) := ordRes (ht j) z
  obtain ⟨V,v,hv,m,q,c,_,_,C,S,_⟩ := uniformColumns O e ze d a t ha x ⟨hl,he⟩
  let u := v.trans (z.trans l)
  refine ⟨V,u.trans i,hv,v.trans ze,m,q,c,?_,?_⟩
  · intro j
    obtain ⟨hj,f,hf⟩ := C j
    refine ⟨?_,hj⟩
    rw [hf]
    exact combKer (M := M) (s := s) (l := i) (c := b) (fun j => (R j).property) u f
  · intro W w y hy k P hp ho
    obtain ⟨T,j,hy',g,hg⟩ := H W (w.trans u) ⟨P,hp⟩ y hy
    have E : comb O (res O (j.trans w) ∘ (res O v ∘ a)) g = res O j P :=
      (sumEq (O := O) (res O (j.trans (w.trans u)) ∘ b) g).trans hg
    obtain ⟨Y,f,hy'',h,hh,eq⟩ := S y (w hy) T (j.trans w) hy' k g
      (E.symm ▸ ordRes ho j)
    rw [E] at eq
    exact ⟨Y,f.trans j,hy'',h,hh,eq⟩

lemma exactAt {l : V ≤ U} (ve : V ≤ chartDomain e) (st : strict O M F d s)
    (hc : ∀ j, c j ∈ FourVolumes.AN05.relations M s l)
    (hs : kernelSpans M s l d q c)
    (ha : ∀ j, VHas O e d (q j) (c j) (a j))
    {y : X} (w : W ≤ V) (hw : y ∈ W) (k : ℤ)
    (P : Vec O W r) (b : Fin r → polynomialOn O n W) (hb : VHas O e d k P b) :
    inPieceAt O F ⟨y,hw⟩ (k-1) (familyMap M s (w.trans l) P) ↔
      (fun i => pg O e (ve (w hw)) hw (b i)) ∈ LinearMap.range
        (Matrix.of fun i j => pg O e (ve (w hw)) (w hw) (a j i)).mulVecLin := by
  have we := w.trans ve
  constructor
  · rintro ⟨T,t,ht,H⟩
    rw [st.2 T (t.trans (w.trans l))] at H
    obtain ⟨D,u,_,hd,Q,hQ,eq⟩ := H ⟨y,ht⟩
    rw [StrictProof.rr,familyMap_restrict] at eq
    let j := u.trans t
    change Vec O D r at Q
    have hR := perturb (j.trans we) (hb.res we j) hQ
    obtain ⟨Y,i,hi,f,hf,ef⟩ := hs D (j.trans w) y hd k (res O j P - Q)
      (by
        change familyMap M s _ _ = 0
        erw [map_sub]
        exact sub_eq_zero.mpr eq.symm) (fun z => (hR z).1)
    have ye := i.trans (j.trans we)
    obtain ⟨g,hg⟩ := vExists ye hf
    have hC := vComb ye (fun z => (ha z).res ve (i.trans (j.trans w))) hg
    refine ⟨fun z => pg O e (ye hi) hi (g z),?_⟩
    funext z
    have E := ((hC z).eq (hR.res (j.trans we) i z) ye).mp (by
      rw [show comb O (fun z => res O (i.trans (j.trans w)) (c z)) f = res O i (res O j P - Q) from ef,sub_self]
      exact AddSubgroup.zero_mem _)
    have G := congrArg (pg O e (ye hi) hi) E
    simp only [map_sum,map_mul,pgRes] at G
    exact G
  · rintro ⟨f,hf⟩
    obtain ⟨T,t,ht,g,hg,eg⟩ := vApprox we (fun z => (ha z).res ve w) hb hw f (by
      intro i
      simp only [pgRes]
      exact congrFun hf i)
    refine ⟨T,t,ht,?_⟩
    rw [st.2 T (t.trans (w.trans l))]
    intro z
    refine ⟨T,le_rfl,t.trans (w.trans l),z.property,_,eg,?_⟩
    erw [map_sub,StrictProof.rid,familyMap_restrict]
    have H : familyMap M s (t.trans (w.trans l))
        (comb O (res O t ∘ (res O w ∘ c)) g) = 0 := combKer hc (t.trans w) g
    erw [H,sub_zero]
    rfl

end GoodProof

theorem goodSupport : goodSupportType.{u} := by
  intro X A O M hM F B hF n e x hx he
  obtain ⟨U,hu,u,r,d,s,gen,st,ker⟩ := strictLifts O M F B hF ⟨x,hx⟩
  obtain ⟨V,l,hv,ve,m,q,c,hc,hs⟩ := GoodProof.columnsForKernel hM s d hu he
  choose a ha using fun j => vExists ve (hc j).2
  refine ⟨U,hu,u,r,d,s,gen,st,ker,V,l,hv,ve,m,q,c,a,fun j => ⟨(hc j).1,ha j⟩,?_⟩
  intro y hy
  refine ⟨iso O e (ve hy),(chartGerms O e y (ve hy)).2.2.choose_spec,?_⟩
  intro D
  refine ⟨fun z => (minorSupport D z).2,?_,?_⟩
  · intro k v h
    obtain ⟨W,w,hw,b,hb⟩ := liftPoly O e (ve hy) hy v
    have H (i) : pureDeg O (k-d i) (b i) := fun α hα => h i α ((hb i).2 hα)
    choose P hP using fun i => liftHas O e (w.trans ve) (H i)
    exact ⟨W,w,hw,P,b,hP,fun i => (hb i).1⟩
  · intro W w hw k P b hb
    exact GoodProof.exactAt ve st (fun j => (hc j).1) hs ha w hw k P b hb

end JointExpansions.AN19
