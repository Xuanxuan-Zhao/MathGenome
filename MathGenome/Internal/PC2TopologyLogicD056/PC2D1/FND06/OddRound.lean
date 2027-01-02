import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddCollapse
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddLower
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrefixAgreement
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddRound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OddBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OddCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OddLower
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.OddRound
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity PreExtender FixedDelta D01_09c2
universe u
set_option maxHeartbeats 1800000
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}

theorem nodeSection {A k s t q f : M} (h : assumptions W P A) (hk : W.r k P.ω)
    (gf : graphOn W.r f k) (sq : sync W P k s t q) (nd : node W.r P.S k q f) :
    sectionMem W P k s t f := by
  refine ⟨hk,⟨gf,?_⟩,q,sq,nd⟩
  intro i y gy
  obtain ⟨p,hp,_,atIndex⟩ := nd
  obtain ⟨a,b,c,_,gb,gc,pc⟩ := atIndex i ((gf.1.1 i).mpr ⟨y,gy⟩)
  obtain ⟨_,_,_,bounds⟩ := h.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1.1 p hp
  obtain ⟨u,v,_,hv,pv⟩ := bounds i c gc
  obtain ⟨_,rfl⟩ := (pairEquality W.r (zf h) a b u v c c pc pv).mp rfl
  rwa [vals gf gy gb]

theorem insertKnown {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}) :
    ∀ A, assumptions W P A → ∀ h k l n s t κ b p L η τ d x g,
    Internal.Succ W h k → W.r k P.ω → Internal.Succ W k l →
    sectionTest W P H k s t l n κ b →
    (∀ ν z, Internal.Realizes W H.val ν P.δ n z κ b → Internal.Get W z l L → Internal.Get W z (W.num 0) P.S → Internal.Succ W L ν) →
    insertBeforeLast W k l n p → entries W P.S L h k g x →
    Internal.Realizes W H.val η P.δ l x τ d → Internal.Lower W l n p κ b τ d →
    ∃ ν f z a, W.r ν η ∧ Internal.Succ W L ν ∧ sectionMem W P k s t f ∧
      cut W.r f h g ∧ graphValue W.r f h a ∧ Internal.Get W z k (W.pair h a) ∧
      entries W P.S L k l f z ∧ Internal.Realizes W H.val ν P.δ n z κ b ∧
      Internal.Match W l p x z := by
  intro A h i k l n s t κ b p L η τ d x g ik hk kl test decl ins old rx low
  have F := zf h
  obtain ⟨ν,z,lt,rz,mt⟩ := lowerInternal W (zfc h) H.val H.property η P.δ
    rx.2.2.1.1 l n p κ b τ d x rx low
  have move : ∀ j a, W.r j k → Internal.Get W x j a → Internal.Get W z j a := by
    intro j a hj ga
    obtain ⟨m,y,pm,xy,zy⟩ := mt j ((kl j).mpr (.inl hj))
    rwa [getUnique F pm (ins.2.1 j hj),getUnique F xy ga] at zy
  have zk : W.r (W.num 0) k := by
    have hi := (omegaOrder W.r F _ (D01_09e1.omega h)).1 _ hk _ ((ik i).mpr (.inr rfl))
    rcases ((omegaOrder W.r F _ (D01_09e1.omega h)).2 i hi).2.2.2.1 _ (zeroNat h) with a|a|a
    · exact (ik _).mpr (.inl a)
    · exact (ik _).mpr (.inr a)
    · exact (W.zero _ a).elim
  have head := move _ _ zk old.2.1
  obtain ⟨m,y,pm,xy,last⟩ := mt k ((kl k).mpr (.inr rfl))
  rw [getUnique F pm ins.2.2,getUnique F xy old.2.2.1] at last
  obtain ⟨S,f,q,hs,gf,sq,nd,slots⟩ := test ν z rz
  obtain rfl := getUnique F head hs
  obtain ⟨j,a,ij,_,ga,za⟩ := slots i ((ik i).mpr (.inr rfl))
  rw [succEq F ij ik] at za
  refine ⟨ν,f,z,a,lt,decl ν z rz last head,nodeSection h hk gf sq nd,
    ⟨old.1,graphSub F old.1 ?_⟩,ga,za,⟨gf,head,last,slots⟩,rz,mt⟩
  intro u hu v gv
  obtain ⟨j,c,uj,jk,gc,xc⟩ := old.2.2.2 u hu
  obtain ⟨j',c',uj',_,gc',zc'⟩ := slots u ((ik u).mpr (.inl hu))
  rw [succEq F uj' uj] at zc'
  have eq := (W.pair_injective (getUnique F (move _ _ jk xc) zc')).2
  rwa [vals old.1 gv gc,eq]

theorem insertion_conditional : insertionExpected.{u} := by
  intro M _ W P H A h i k l n s t κ b p L η τ d x g ik hk kl test decl ins old rx low
  refine insertKnown W P H A h i k l n s t κ b p L η τ d x g ik hk kl test ?_ ins old rx low
  exact fun ν z rz last head => (decl ν z rz L P.S last head).2

theorem emptyGraph {f : M} (F : modelsZF W.r) (gf : graphOn W.r f (W.num 0)) :
    f = W.num 0 := by
  apply setExt F
  intro x
  refine iff_of_false (fun hx => ?_) (W.zero x)
  obtain ⟨i,hi,_⟩ := gf.2 x hx
  exact W.zero _ hi

theorem identityRestrictions (F : modelsZF W.r) : Restrictions (base W) (base W) id id := by
  intro a
  obtain ⟨_,φ,v,e⟩ := D.binary (R := fun x y : M => x = y) (deq W.r true false)
  obtain ⟨g,hg,eg⟩ := (exactGraph W.r F φ v a (by
    intro x _
    simp only [e]
    exact ⟨x,rfl,fun _ hy => hy.symm⟩)).exists
  exact ⟨g,hg,fun x hx => (eg x x).mpr ⟨hx,(e x x).mpr rfl⟩⟩

theorem root_conditional : rootExpected.{u} := by
  intro M _ W P H A h T L L₁ R Γ lt _ tree
  have F := zf h
  obtain ⟨_,_,_,root,_,rule⟩ := tree
  have gz : graphOn W.r (W.num 0) (W.num 0) := (emptySeq P.X).1
  obtain ⟨k,s,t,l,n,κ,b,r,gt,st,ss,_,val,req,test,init,_⟩ := rule _ _ root gz
  obtain rfl := vals lt.1 lt.2.1 gt
  have ek := graphDomain F st.1 gz
  subst k
  have es := emptyGraph F ss.1
  subst s
  have el := succEq F req.1 (W.succ 0)
  subst l
  have en := succEq F req.2.1 (W.succ 1)
  subst n
  have rx := init rfl
  let x : Fin 2 → M := ![P.S,L]
  obtain ⟨S,f,q,hs,gf,sq,nd,_⟩ := test L₁ _ rx
  obtain rfl := getUnique F (vectorGet F x 0) hs
  have ef := emptyGraph F gf
  subst f
  exact ⟨κ,b,r,val,req,⟨nodeSection h (zeroNat h) gf sq nd,_,_,_,W.succ 0,W.succ 1,
    ⟨gz,vectorGet F x 0,vectorGet F x 1,fun i hi => (W.zero i hi).elim⟩,rx⟩,
    fun _ _ => Iff.rfl,identityRestrictions F⟩

theorem decodeInjection {n m : ℕ} {p : M} (F : modelsZF W.r)
    (hp : Internal.Inj W (W.num n) (W.num m) p) :
    ∃ i : Fin n ↪ Fin m, p = injectionCode W i := by
  have atSlot (i : Fin n) : ∃ j : Fin m, Internal.Get W p (W.num i.val) (W.num j.val) := by
    obtain ⟨x,hx,lt⟩ := hp.2.2.2.1 _ (numMem W i.isLt)
    obtain ⟨j,rfl⟩ := numIndex lt
    exact ⟨j,hx⟩
  choose f hf using atSlot
  have inj : Function.Injective f := by
    intro i j eq
    have hi := hf i
    rw [eq] at hi
    exact Fin.ext (W.num_injective (hp.2.2.2.2 _ _ _ (numMem W i.isLt)
      (numMem W j.isLt) hi (hf j)))
  refine ⟨⟨f,inj⟩,vecExt F hp.1 hp.2.2.1 (vectorVec F (fun i => W.num (f i).val)) ?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := numIndex hx
  exact ⟨_,hf i,vectorGet F (fun i => W.num (f i).val) i⟩

theorem readElasticCode {n : ℕ} {b : M} (F : modelsZF W.r)
    (el : Internal.Elastic W (W.num n) b) (τ : M) :
    TypeRecords.Elastic W (n := n) ⟨τ,b⟩ := by
  obtain ⟨hn,t,lab,mem⟩ := el
  let v : Fin n → M := fun i => W.pair (W.num 0) (W.num i.val)
  have eq : t = vectorCode W n v := by
    refine vecExt F hn lab.1 (vectorVec F v) ?_
    intro x hx
    obtain ⟨i,rfl⟩ := numIndex hx
    exact ⟨_,lab.2 _ hx,vectorGet F v i⟩
  subst t
  exact mem

theorem supply_conditional : supplyExpected.{u} := by
  intro M _ W Z H k δ κ b τ d p β ins el exc kd bd
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨i,rfl⟩ := decodeInjection F ins.1
  obtain ⟨l,pl,e,small,cp,bs,ls,ia,st,y,_,_,_,_,_,_,ch⟩ :=
    D01_09c4.oneStep.{u,u} W Z H δ i ⟨κ,b⟩ ⟨τ,d⟩ (readElasticCode F el τ) exc kd β bd
  exact ⟨i,rfl,l,pl,e,small,cp,bs,ls,ia,st,y,ch⟩

variable {H : {B // Hierarchy W B}} {A T L L₁ R Γ q : M}

/-- Recover the response test from the edge ending at length m+1. -/
theorem priorElastic (h : assumptions W P A) (tree : construction W P H T L L₁ R Γ)
    {m n : ℕ} (mn : m < n) (qr : W.r q R) (gq : graphOn W.r q (W.num n))
    {x l τ d : M} (gx : graphValue W.r q (W.num m) (W.pair x (Internal.pack W l τ d))) :
    admissible W P l τ d ∧ Internal.Elastic W l d := by
  have F := zf h
  obtain ⟨V,_,tr,_,_,rule⟩ := tree
  obtain ⟨i,hi,gi,rangeQ⟩ := tr.1 q qr
  obtain rfl := graphDomain F gi gq
  obtain ⟨Y,prod⟩ := (existsProduct W.r F P.X V).exists
  have sq : Omega.finiteSeq W.r Y (W.num n) q := by
    refine ⟨gq,fun j c gc => ?_⟩
    obtain ⟨a,b,ha,hb,k⟩ := rangeQ j c gc
    exact (prod c).mpr ⟨a,ha,b,hb,k⟩
  obtain ⟨v,cv,vr⟩ : ∃ v, cut W.r q (W.num (m+1)) v ∧ W.r v R := by
    rcases Nat.eq_or_lt_of_le mn with eq|lt
    · exact ⟨q,⟨by rw [show m+1 = n from eq]; exact gq,fun _ => id⟩,qr⟩
    obtain ⟨v,cv⟩ := getCut h hi sq (numMem W lt)
    exact ⟨v,cv,tr.2 q qr _ gq _ (numMem W lt) v cv⟩
  have ms := numMem W (show m < m+1 by omega)
  obtain ⟨z,gz⟩ := (cv.1.1.1 _).mp ms
  rw [vals gq (gvSub cv.2 gz) gx] at gz
  obtain ⟨_,hv,gv,bv⟩ := tr.1 v vr
  obtain rfl := graphDomain F gv cv.1
  have sv : Omega.finiteSeq W.r Y (W.num (m+1)) v :=
    ⟨cv.1,fun _ _ g => sq.2 _ _ (gvSub cv.2 g)⟩
  obtain ⟨u,cu⟩ := getCut h hv sv ms
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,edge⟩ :=
    rule u _ (tr.2 v vr _ cv.1 _ ms u cu) cu.1
  obtain ⟨_,σ,e,eq,resp⟩ := (edge _ _ _ _ (W.succ m) cu cv.1 gz).mp vr
  obtain ⟨rfl,eq'⟩ := W.pair_injective eq
  obtain ⟨rfl,rfl⟩ := W.pair_injective eq'
  exact ⟨resp.1,resp.2.1⟩

/-- Identify the actual predecessor and the request arity inside the supplier. -/
theorem supplierRequest (h : assumptions W P A) (lt : listing W P T)
    (tree : construction W P H T L L₁ R Γ)
    {m n k : ℕ} (mn : m < n) (qr : W.r q R) (gq : graphOn W.r q (W.num n))
    {s t v : M} (ss : Omega.finiteSeq W.r P.X (W.num (k+1)) s)
    (st : Omega.finiteSeq W.r P.ω (W.num (k+1)) t)
    (gt : graphValue W.r T (W.num n) t) (gv : graphValue W.r T (W.num m) v)
    (cv : cut W.r t (W.num k) v)
    (input : ∀ j x, graphValue W.r s j x → ∃ w, graphValue W.r q j (W.pair x w)) :
    ∃ κ b r p x τ d, graphValue W.r Γ q (Internal.pack W (W.num (k+3)) κ b) ∧
      request W P H (W.num (k+1)) s t (W.num (k+2)) (W.num (k+3)) κ b r ∧
      sectionTest W P H (W.num (k+1)) s t (W.num (k+2)) (W.num (k+3)) κ b ∧
      transition W P H T Γ q (W.num n) (W.num (k+1)) s t (W.num (k+2)) (W.num (k+3)) κ b ∧
      graphValue W.r q (W.num m) (W.pair x (Internal.pack W (W.num (k+2)) τ d)) ∧
      insertBeforeLast W (W.num (k+1)) (W.num (k+2)) (W.num (k+3)) p ∧
      (admissible W P (W.num (k+2)) τ d ∧ Internal.Elastic W (W.num (k+2)) d) ∧
      Internal.Exceeds W H P.δ (W.num (k+2)) (W.num (k+3)) p κ b τ d := by
  have F := zf h
  have rule := tree.choose_spec.2.2.2.2
  obtain ⟨a,u,t',l,N,κ,b,r,gt',st',su,inp,val,req,test,_,trans,_⟩ := rule q _ qr gq
  obtain rfl := vals lt.1 gt gt'
  obtain rfl := graphDomain F st'.1 st.1
  obtain rfl := succEq F req.1 (W.succ (k+1))
  obtain rfl := succEq F req.2.1 (W.succ (k+2))
  have us : u = s := by
    have agree : ∀ i, W.r i (W.num (k+1)) → ∃ y, graphValue W.r u i y ∧ graphValue W.r s i y := by
      intro i hi
      obtain ⟨x,w,gx,ux⟩ := inp i hi
      obtain ⟨y,sy⟩ := (ss.1.1.1 i).mp hi
      obtain ⟨z,gy⟩ := input _ _ sy
      obtain ⟨rfl,_⟩ := W.pair_injective (vals gq gx gy)
      exact ⟨_,ux,sy⟩
    apply setExt F
    intro z
    constructor
    · apply graphSub F su.1 _ z
      intro i hi x gx
      obtain ⟨y,uy,sy⟩ := agree i hi
      rwa [vals su.1 gx uy]
    · apply graphSub F ss.1 _ z
      intro i hi x gx
      obtain ⟨y,uy,sy⟩ := agree i hi
      rwa [vals ss.1 gx sy]
  subst u
  have tr := trans (fun e => W.zero _ (e ▸ numMem W mn))
  obtain ⟨_,j,a,u,v',x,τ,d,p,_,gj,ak,cv',_,gx,_,ins,exc⟩ := id tr
  obtain rfl := succPred F ak
  obtain rfl := cutEq F st.1 cv cv'
  obtain ⟨i,hi,si,_⟩ := lt.2.2.2 _ _ gv
  obtain rfl := (lt.2.2.1 _ ⟨i,hi,si⟩).unique gj gv
  exact ⟨κ,b,r,p,x,τ,d,val,req,test,tr,gx,ins,priorElastic h tree mn qr gq gx,exc⟩

theorem codedMap (F : modelsZF W.r) (f : M → M)
    (df : Def₂ W.r (fun x y => f x = y)) :
    Restrictions (base W) (base W) id f := by
  intro a
  obtain ⟨_,φ,v,e⟩ := D.binary (R := fun x y => f x = y) (df true false)
  obtain ⟨g,hg,eg⟩ := (exactGraph W.r F φ v a (by
    intro x _
    simp only [e]
    exact ⟨f x,rfl,fun _ hy => hy.symm⟩)).exists
  exact ⟨g,hg,fun x hx => (eg x (f x)).mpr ⟨hx,(e x _).mpr rfl⟩⟩

section
variable {S B Y : Iteration.Stage.{u}} {p : B.X → M} {s : S.X → M} {y : Y.X → M}

theorem composeDef (vp : View (base W) B p) {j : M → B.X} {f : B.X → Y.X}
    (dj : Def₂ W.r (fun x z => p (j x) = z))
    (df : Def₂ W.r (fun x z => ∃ w, p w = x ∧ y (f w) = z)) :
    Def₂ W.r (fun x z => y (f (j x)) = z) := by
  intro α i k
  have d : D W.r (fun v : α → M => ∃ b, p (j (v i)) = b ∧
      ∃ w, p w = b ∧ y (f w) = v k) :=
    D.ex ((dj (some i) none).and (df none (some k)))
  have eq : (fun v : α → M => y (f (j (v i))) = v k) =
      (fun v => ∃ b, p (j (v i)) = b ∧ ∃ w, p w = b ∧ y (f w) = v k) := by
    funext v
    apply propext
    constructor
    · exact fun h => ⟨_,rfl,_,rfl,h⟩
    · rintro ⟨_,rfl,w,hw,he⟩
      rwa [vp.inj hw] at he
  rw [eq]
  exact d

theorem viewMem (vp : View (base W) B p) (a b : B.X) :
    W.r (p a) (p b) ↔ B.r a b := by
  rw [show W.r (p a) (p b) ↔ _ from vp.members b (p a)]
  exact ⟨fun ⟨c,hc,heq⟩ => vp.inj heq ▸ hc,fun h => ⟨_,h,rfl⟩⟩

theorem viewSmaller (vs : View (base W) S s) (vp : View (base W) B p)
    {a : S.X} {b : B.X} (lt : W.r (s a) (p b)) :
    Iteration.Smaller (S := S) (T := B) a b := by
  obtain ⟨c,hc,ec⟩ := (vp.members b _).mp lt
  have matchPoint (x : Below S.r a) : ∃ z : Below B.r c, p z.val = s x.val := by
    have hx := (viewMem vs _ _).mpr x.property
    rw [← ec] at hx
    obtain ⟨z,hz,eq⟩ := (vp.members c _).mp hx
    exact ⟨⟨z,hz⟩,eq⟩
  choose f hf using matchPoint
  have bij : Function.Bijective f := by
    constructor
    · intro x z eq
      exact Subtype.ext (vs.inj ((hf x).symm.trans (eq ▸ hf z)))
    · intro z
      have hz := (viewMem vp _ _).mpr z.property
      rw [ec] at hz
      obtain ⟨x,hx,eq⟩ := (vs.members a _).mp hz
      exact ⟨⟨x,hx⟩,Subtype.ext (vp.inj ((hf _).trans eq))⟩
  refine ⟨c,hc,Equiv.ofBijective f bij,fun x z => ?_⟩
  change S.r x.val z.val ↔ B.r (f x).val (f z).val
  rw [← viewMem vp, hf, hf, viewMem vs]
end

/-- Choose the bound in the even supplier. This uses only finitely many
ambient ordinal comparisons, even for an externally ill-founded root. -/
theorem strengthBound (h : assumptions W P A) {n : ℕ} (D : Prefix W P n) :
    ∃ β, (D.t.M (2*n)).r β (D.j (2*n) P.δ) ∧
      ∀ ρ, (D.t.M (2*n)).r β ρ → (D.t.M (2*n)).r ρ (D.j (2*n) P.δ) →
        ∀ j c, D.t.At j c → W.r (D.p j c.B.support) (D.p (2*n) ρ) := by
  have od := h.1.1.1
  have bounds (i : ℕ) : ∃ b, W.r b P.δ ∧ ∀ r, W.r r P.δ → W.r b r →
      ∀ j, j < i → ∀ c, D.t.At j c → W.r (D.p j c.B.support) r := by
    induction i with
    | zero =>
      obtain ⟨w,_,hw⟩ := h.1.2.1
      exact ⟨w,hw,fun _ _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ i ih =>
      obtain ⟨b,hb,prior⟩ := ih
      by_cases act : ∃ c, D.t.At i c
      · obtain ⟨c,hc⟩ := act
        have sc := (D.steps i c hc).2.2.1
        obtain ⟨a,ha,ab,ac⟩ : ∃ a, W.r a P.δ ∧ (W.r b a ∨ b = a) ∧
            (W.r (D.p i c.B.support) a ∨ D.p i c.B.support = a) := by
          rcases (ordinalComparison W.r (zf h) _ _ (ordMember od hb) (ordMember od sc)).1
            with lt|e|gt
          · exact ⟨_,sc,.inl lt,.inr rfl⟩
          · exact ⟨_,sc,.inr e,.inr rfl⟩
          · exact ⟨_,hb,.inr rfl,.inl gt⟩
        refine ⟨a,ha,fun r hr ar j hj d hd => ?_⟩
        have down' : ∀ x, W.r x a ∨ x = a → W.r x r := fun x hx =>
          hx.elim (fun xa => (ordMember od hr).1 a ar x xa) (fun e => e.symm ▸ ar)
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|ji
        · obtain ⟨t,ht⟩ := hc
          obtain ⟨u,hu⟩ := hd
          have e : d = c := Option.some.inj (hu.symm.trans ht)
          subst d
          exact down' _ ac
        exact prior r hr (down' _ ab) j ji d hd
      · refine ⟨b,hb,fun r hr br j hj c hc => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|ji
        · exact (act ⟨c,hc⟩).elim
        exact prior r hr br j ji c hc
  obtain ⟨b,hb,prior⟩ := bounds (2*n)
  have v := D.view (2*n) le_rfl
  have delta := D.delta (2*n) le_rfl
  rw [← delta] at hb
  obtain ⟨β,hβ,eb⟩ := (v.members _ _).mp hb
  refine ⟨β,hβ,fun ρ lt rd j c hc => ?_⟩
  have cut := (viewMem v _ _).mpr rd
  rw [delta] at cut
  have br := (viewMem v _ _).mpr lt
  rw [eb] at br
  have hj : j < 2*n := hc.choose
  exact prior _ cut br j hj c hc

theorem supportBelow {δ : M} (F : modelsZF W.r) (e : Over W)
    (small : inV W e.E.graph δ) : W.r e.B.support δ := by
  obtain ⟨X,_,allX⟩ := e.E.laws.top 1
  obtain ⟨a,d,_,hd,p,hp,c,_,t,ht,ep⟩ := e.E.codes.1 X
  have ed : d = e.B.support := by
    apply setExt F
    intro x
    rw [← e.ambient]
    exact ⟨hd.1 x,fun hx => (hd.2 ⟨x,hx⟩).mpr ((allX (fun _ => ⟨x,hx⟩)).mp trivial)⟩
  have tp := (ep t).mpr (.inr rfl)
  have dt := (ht d).mpr (.inr rfl)
  have os := e.B.large.ord
  rw [e.ambient] at hp tp dt os
  rw [ed] at dt
  exact ordLt F os (down F (down F (down F small hp) tp) dt)

theorem lowerCode {n m : ℕ} {i : Fin n ↪ Fin m} {κ b τ d : M} (F : modelsZF W.r)
    (low : TypeRecords.Lower W i ⟨κ,b⟩ ⟨τ,d⟩) :
    Internal.Lower W (W.num n) (W.num m) (injectionCode W i) κ b τ d := by
  let v : Fin n → M := fun j => W.pair (W.num 0) (W.num j.val)
  refine ⟨low.1,injectionValid F i,vectorCode W n v,⟨vectorVec F v,?_⟩,low.2⟩
  intro x hx
  obtain ⟨j,rfl⟩ := numIndex hx
  exact vectorGet F v j

/-- Identify the fields of a packed response in two different transitive presentations. -/
theorem fieldsAgree {S B : Iteration.Stage.{u}} {p : B.X → M} {s : S.X → M}
    (F : modelsZF W.r) (vs : View (base W) S s) (vp : View (base W) B p)
    {U : World S.X} {V : World B.X} (ur : U.r = S.r) (vr : V.r = B.r)
    {l τ d : S.X} {l' τ' d' : B.X}
    (eq : s (Internal.pack U l τ d) = p (Internal.pack V l' τ' d')) :
    s τ = p τ' ∧ s d = p d' := by
  have pair {T : Iteration.Stage.{u}} {j : T.X → M} (v : View (base W) T j)
      {Z : World T.X} (zr : Z.r = T.r) (a b : T.X) :
      j (Z.pair a b) = W.pair (j a) (j b) := by
    have two {x y t} (h : twoSet Z.r x y t) : twoSet W.r (j x) (j y) (j t) := by
      rw [zr] at h
      intro z
      apply (v.members t z).trans
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ((h i).mp hi).imp (congrArg j) (congrArg j)
      · rintro (rfl|rfl)
        · exact ⟨_,(h _).mpr (.inl rfl),rfl⟩
        · exact ⟨_,(h _).mpr (.inr rfl),rfl⟩
    obtain ⟨_,h,_,g,r⟩ := Z.pairs a b
    exact (pairExists W.r F _ _).unique ⟨_,two h,_,two g,two r⟩ (W.pairs _ _)
  unfold Internal.pack at eq
  rw [pair vs ur,pair vs ur,pair vp vr,pair vp vr] at eq
  obtain ⟨e,f⟩ := W.pair_injective eq
  exact ⟨e,(W.pair_injective f).2⟩

/-- Preserve the labelled insertion in a second model. -/
theorem moveInsertion {N : Type u} [Nonempty N] {Z : World N}
    (F : modelsZF W.r) (G : modelsZF Z.r) {k : ℕ} {i : Fin (k+2) ↪ Fin (k+3)}
    (ins : insertBeforeLast W (W.num (k+1)) (W.num (k+2)) (W.num (k+3)) (injectionCode W i)) :
    insertBeforeLast Z (Z.num (k+1)) (Z.num (k+2)) (Z.num (k+3)) (injectionCode Z i) := by
  have move (j : Fin (k+2)) (a : ℕ)
      (h : Internal.Get W (injectionCode W i) (W.num j.val) (W.num a)) :
      Internal.Get Z (injectionCode Z i) (Z.num j.val) (Z.num a) := by
    have e : (i j).val = a := W.num_injective
      (getUnique F (vectorGet F (fun b => W.num (i b).val) j) h)
    rw [← e]
    exact vectorGet G (fun b => Z.num (i b).val) j
  refine ⟨injectionValid G i,?_,move ⟨k+1,by omega⟩ _ ins.2.2⟩
  intro x hx
  obtain ⟨j,rfl⟩ := numIndex hx
  exact move ⟨j.val,by omega⟩ _ (ins.2.1 _ (numMem W j.isLt))


/- Hierarchies need only agree on tagged applications. There is no
   extensionality hypothesis on their sets of predicate codes. -/
namespace Formula
omit [Nonempty M] in
theorem sameTruth {B C : TypeRecords.Stage M}
    (lo : ∀ i j p c d x, Internal.L W B i j p c d x ↔ Internal.L W C i j p c d x)
    (el : ∀ i d k x, Internal.D W B i d k x ↔ Internal.D W C i d k x)
    (η n k d x c : M) :
    Internal.truth W B η n k d x c ↔ Internal.truth W C η n k d x c := by
  have atom {R : M → M → Prop} {a b : M} (h : Internal.atom W R a b) :
      Internal.holds W B b ↔ Internal.holds W C b := by
    rcases h with ⟨_,rfl⟩|⟨t,_,_,_,_,ht,_,_,_,rfl⟩|⟨i,j,p,_,_,_,y,z,v,_,_,_,_,_,rfl⟩|
      ⟨i,_,_,_,y,z,v,_,_,_,_,_,rfl⟩
    · simp [Internal.holds,zero_ne_pair]
    · rcases ht with rfl|rfl|rfl <;> simp [Internal.holds,pairEq,numEq]
    · simpa [Internal.holds,pairEq,numEq,Internal.L] using lo i j p y z v
    · simpa [Internal.holds,pairEq,numEq,Internal.D] using el i y z v
  have steps : EvalStep W (Internal.value W n k d x) B η =
      EvalStep W (Internal.value W n k d x) C η := by
    funext J s a z
    apply propext
    refine or_congr ?_ Iff.rfl
    apply exists_congr
    intro b
    apply and_congr_right
    intro ab
    rw [atom ab]
  change Eval W _ B η _ _ _ ↔ Eval W _ C η _ _ _
  unfold Eval
  rw [steps]

def Same (H G : {B // Hierarchy W B}) (η : M) : Prop :=
  ∀ d n x k b, Internal.Realizes W H.val η d n x k b ↔ Internal.Realizes W G.val η d n x k b

theorem sameClauses {G : {B // Hierarchy W B}} {η : M}
    (Z : SetTheory.models W.r Core.ZFC) (ih : ∀ v, W.r v η → Same H G v)
    (i j p c d x k : M) :
    (Internal.LowerClause W H.val η i j p c d x → Internal.LowerClause W G.val η i j p c d x) ∧
    (Internal.ElasticClause W H.val η d k i x → Internal.ElasticClause W G.val η d k i x) := by
  constructor
  · rintro ⟨hp,hx,v,t,b,z,hv,eq,r,mt⟩
    exact ⟨hp,hx,v,t,b,z,hv,eq,(ih v hv _ _ _ _ _).mp r,mt⟩
  rintro ⟨id',ik,kd,v,sv,dv,t,st⟩
  have hv := (sv v).mpr (.inr rfl)
  refine ⟨id',ik,kd,v,sv,dv,t,?_⟩
  intro l dl kl ld
  obtain ⟨e,sm,cp,ls,ia,es,b,r,s⟩ := st l dl kl ld
  refine ⟨e,sm,cp,ls,ia,es,b,(ih v hv _ _ _ _ _).mp r,?_⟩
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have od := (TypeArchive.inaccDomain F id' t.1).1.1
  have lv := (D01_09e1.ord dv.1).1 d (ordLt F od dv) _ ld
  obtain ⟨b',real⟩ := types W Z H.val v d i x l dv.1 dl lv dv t
  have eq := real.2.2.2.2.symm.trans ((ih v hv d i x l b').mp real).2.2.2.2
  rwa [← eq]

theorem same {G : {B // Hierarchy W B}} (Z : SetTheory.models W.r Core.ZFC)
    (dh : Defined W H) (dg : Defined W G) : ∀ η, Same H G η := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  refine setInduction F ?_ ?_
  · unfold Same
    repeat' first | refine dReal Z dh _ _ _ _ _ _ | refine dReal Z dg _ _ _ _ _ _
                  | apply D.all | apply diff
  intro η ih d n x k b
  by_cases o : IsOrdinal W.r η
  · have both := sameClauses Z ih
    have rev := sameClauses (H := G) (G := H) (η := η) Z
      (fun v hv a i y t e => (ih v hv a i y t e).symm)
    have lo (i j p c a y) : Internal.L W (H.val η) i j p c a y ↔
        Internal.L W (G.val η) i j p c a y := by
      rw [(H.property η o).1,(G.property η o).1]
      exact and_congr_right' (and_congr_right' (and_congr_right'
        ⟨(both i j p c a y k).1,(rev i j p c a y k).1⟩))
    have el (i a t y) : Internal.D W (H.val η) i a t y ↔ Internal.D W (G.val η) i a t y := by
      rw [(H.property η o).2,(G.property η o).2]
      exact and_congr_right' (and_congr_right' (and_congr_right'
        ⟨(both i i i i a y t).2,(rev i i i i a y t).2⟩))
    simp only [Internal.Realizes,Internal.completeType,sameTruth lo el]
  exact iff_of_false (fun r => o r.2.2.1.1) (fun r => o r.2.2.1.1)

open FirstOrder.Language
variable {α : Type}
abbrev Family (α : Type) := ∀ {M : Type u} (W : World M), {B // Hierarchy W B} → (α → M) → Prop

def Describes (Q : Family.{u} α) : Prop :=
  ∃ p : Form α, ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ H, Defined W H → ∀ s, Core.satisfies W.r p s ↔ Q W H s

theorem plain {Q : Uniform.Family.{u} α} (h : Uniform.U Q) :
    Describes (fun W _ s => Q W s) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun W Z _ _ => hp W Z⟩

theorem real (η d n x k b : α) :
    Describes.{u} (fun W H s => Internal.Realizes W H.val (s η) (s d) (s n) (s x) (s k) (s b)) := by
  obtain ⟨p,hp⟩ := D01_09c2.uniform.{u}
  have read {β : Type} (i j t : β) : Uniform.U.{u} (fun W s =>
      letI : Nonempty _ := ⟨s i⟩
      Core.satisfies W.r p ![s i,s j,s t]) := by
    refine ⟨Formula.relabel ![i,j,t] p,?_⟩
    intro N _ V Z s
    let _ := Core.interpret V.r
    apply Formula.realize_relabel.trans
    apply iff_of_eq
    congr 1
    funext a
    fin_cases a <;> rfl
  have q : Uniform.U.{u} (fun W (s : α → _) => ∃ l r,
      (letI : Nonempty _ := ⟨l⟩
       Core.satisfies W.r p ![s η,l,r]) ∧
      Uniform.Real W l r (s η) (s d) (s n) (s x) (s k) (s b)) := by
    apply Uniform.U.ex
    apply Uniform.U.ex
    exact (read (some (some η)) (some none) none).and
      (Uniform.uReal _ _ _ _ _ _ _ _)
  obtain ⟨φ,hφ⟩ := q
  refine ⟨φ,?_⟩
  intro N _ V Z G dg s
  obtain ⟨B,hB,hp'⟩ := hp V Z
  have dh : Defined V ⟨B,hB⟩ := ⟨p,hp'⟩
  refine (hφ V Z s).trans (Iff.trans ?_ (same Z dh dg _ _ _ _ _ _))
  constructor
  · rintro ⟨l,r,hr,R⟩
    obtain ⟨rfl,rfl⟩ := (hp' _ R.2.2.1.1 _ _).mp hr
    exact (Uniform.real_iff (A := B) (η := s η) (L := (B (s η)).lower)
      (D := (B (s η)).elastic) rfl).mp R
  · intro R
    exact ⟨_,_,(hp' _ R.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,
      (Uniform.real_iff (A := B) (η := s η) (L := (B (s η)).lower)
        (D := (B (s η)).elastic) rfl).mpr R⟩


variable {B C : Family.{u} α}
theorem Describes.and (a : Describes B) (b : Describes C) :
    Describes (fun W H s => B W H s ∧ C W H s) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p ⊓ q,?_⟩
  intro N _ V Z G h s
  let _ := Core.interpret V.r
  exact Formula.realize_inf.trans (and_congr (hp V Z G h s) (hq V Z G h s))

theorem Describes.imp (a : Describes B) (b : Describes C) :
    Describes (fun W H s => B W H s → C W H s) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p.imp q,?_⟩
  intro N _ V Z G h s
  let _ := Core.interpret V.r
  exact Formula.realize_imp.trans (imp_congr (hp V Z G h s) (hq V Z G h s))

theorem Describes.neg (a : Describes B) :
    Describes (fun W H s => ¬ B W H s) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨p.not,?_⟩
  intro N _ V Z G h s
  let _ := Core.interpret V.r
  exact Formula.realize_not.trans (not_congr (hp V Z G h s))

variable {Rel : ∀ {M : Type u} (W : World M), {B // Hierarchy W B} → (α → M) → M → Prop}
theorem Describes.all (a : Describes (fun W H (s : Option α → _) => Rel W H (s ∘ some) (s none))) :
    Describes (fun W H s => ∀ x, Rel W H s x) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨Core.univ p,?_⟩
  intro N _ V Z G h s
  let _ := Core.interpret V.r
  exact (univClause _ _).trans (forall_congr' fun x => hp V Z G h (fun i => i.elim x s))

theorem Describes.ex (a : Describes (fun W H (s : Option α → _) => Rel W H (s ∘ some) (s none))) :
    Describes (fun W H s => ∃ x, Rel W H s x) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨Core.exist p,?_⟩
  intro N _ V Z G h s
  let _ := Core.interpret V.r
  exact (existClause _ _).trans (exists_congr fun x => hp V Z G h (fun i => i.elim x s))

theorem move {N : Type u} [Nonempty N] {V : World N} {G : {B // Hierarchy V B}}
    (Z : SetTheory.models W.r Core.ZFC) (Z' : SetTheory.models V.r Core.ZFC)
    (dh : Defined W H) (dg : Defined V G)
    {j : M → N} (el : SetTheory.elementary W.r V.r j) {n : ℕ}
    {Q : Family.{u} (Fin n)} (d : Describes Q) (s : Fin n → M) :
    Q W H s ↔ Q V G (j ∘ s) := by
  obtain ⟨p,hp⟩ := d
  exact (hp W Z H dh s).symm.trans ((el p s).trans (hp V Z' G dg _))

section
open Uniform
local macro "atoms" : tactic => `(tactic| first
  | refine Uniform.mem _ _ | refine Uniform.eq _ _ | refine Uniform.level _ _
  | refine Uniform.natural _ | refine Uniform.domain _ | refine Uniform.inaccessible _
  | refine Uniform.var _ | refine Uniform.numeral _ | apply Uniform.tpair
  | refine Uniform.vec _ _ | refine Uniform.get _ _ _ | refine Uniform.gv _ _ _
  | refine Uniform.graph _ _ | refine Uniform.ord _ | refine Uniform.inj _ _ _
  | refine Uniform.matching _ _ _ _ | refine Uniform.legal _ _ _
  | apply U.all | apply U.ex | apply U.and | apply U.or | apply U.iff | apply U.neg | apply U.imp
  | refine Uniform.teq ?_ ?_ | refine Uniform.tmem ?_ ?_)

theorem getVal {f g : ∀ {M : Type u}, World M → (α → M) → M}
    (i : α) (a : Uniform.T f) (b : Uniform.T g) : U (fun W s => Internal.Get W (s i) (f W s) (g W s)) := by
  have h : U.{u} (fun W (s : α → _) => ∃ x y, x = f W s ∧ y = g W s ∧
      Internal.Get W (s i) x y) := by
    apply U.ex
    apply U.ex
    exact (a (some ∘ some) (some none)).and ((b (some ∘ some) none).and
      (Uniform.get (some (some i)) (some none) none))
  exact h.congr fun _ _ _ => by simp

theorem valueAt {f : ∀ {M : Type u}, World M → (α → M) → M}
    (i j : α) (a : Uniform.T f) : U (fun W s => graphValue W.r (s i) (s j) (f W s)) := by
  have h : U.{u} (fun W (s : α → _) => ∃ x, x = f W s ∧ graphValue W.r (s i) (s j) x) := by
    apply U.ex
    exact (a some none).and (Uniform.gv (some i) (some j) none)
  exact h.congr fun _ _ _ => by simp

theorem uSucc (i j : α) : U.{u} (fun W s => Internal.Succ W (s i) (s j)) := by
  unfold Internal.Succ
  repeat' atoms
theorem uCut (i j k : α) : U.{u} (fun W s => cut W.r (s i) (s j) (s k)) := by
  unfold cut setIncl
  repeat' atoms
theorem uSeq (Y i j : α) : U.{u} (fun W s => Omega.finiteSeq W.r (s Y) (s i) (s j)) := by
  unfold Omega.finiteSeq
  repeat' atoms
theorem uNode (S i j k : α) : U.{u} (fun W s => node W.r (s S) (s i) (s j) (s k)) := by
  have kur {β : Type} (a b c : β) : U.{u} (fun W s => kuratowski W.r (s a) (s b) (s c)) := by
    apply (Uniform.pair a b c).congr
    intro N _ V Z t
    have F : modelsZF V.r := fun _ h => Z _ (.inr h)
    exact ⟨fun h => h.symm ▸ V.pairs _ _, fun h => (pairExists V.r F _ _).unique h (V.pairs _ _)⟩
  unfold node
  repeat' first | refine kur _ _ _ | atoms


local macro "piece" : tactic => `(tactic| first
  | refine uSucc _ _ | refine uCut _ _ _ | refine uSeq _ _ _ | refine uNode _ _ _ _
  | refine valueAt _ _ ?_ | refine getVal _ ?_ ?_ | atoms)

theorem slotTerm (n k p t v y : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none)
      (s t) (s v) (s y)) := by
  unfold Internal.term Internal.free Internal.derive
  dsimp only [Option.elim,Bool.false_eq_true,ite_true,ite_false]
  repeat' piece

theorem slotAtom (n k p t c b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none)
      (s t)) (s c) (s b)) := by
  unfold Internal.atom Internal.args
  repeat' first | refine slotTerm _ _ _ _ _ _ | piece

theorem slotRename (n k p c b : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) (some (s p)) none (s c) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  repeat' first | refine slotAtom _ _ _ _ _ _ | piece

theorem uFlat (n k b l d : α) : U.{u} (fun W s => flat W (s n) (s k) (s b) (s l) (s d)) := by
  unfold flat initialSlots Internal.slots
  simp only [Set.ext_iff,Set.mem_ofPred_eq]
  repeat' first | refine slotRename _ _ _ _ _ | piece

theorem uElastic (n b : α) : U.{u} (fun W s => Internal.Elastic W (s n) (s b)) := by
  unfold Internal.Elastic Internal.labels
  repeat' piece

theorem uLower (n m p k b t d : α) : U.{u} (fun W s =>
    Internal.Lower W (s n) (s m) (s p) (s k) (s b) (s t) (s d)) := by
  unfold Internal.Lower Internal.labels Internal.pack
  repeat' piece

theorem uInsert (k l n p : α) : U.{u} (fun W s => insertBeforeLast W (s k) (s l) (s n) (s p)) := by
  unfold insertBeforeLast
  repeat' piece

theorem uData (S k f l d : α) : U.{u} (fun W s => dataSlots W (s S) (s k) (s f) (s l) (s d)) := by
  unfold dataSlots
  repeat' piece

theorem uEntries (S L k l f x : α) : U.{u} (fun W s =>
    entries W (s S) (s L) (s k) (s l) (s f) (s x)) := by
  unfold entries
  repeat' piece

def paramData {N : Type u} (P : Data α) (s : α → N) : Data N :=
  ⟨s P.ω,s P.δ,s P.X,s P.Y,s P.γ,s P.δPlus,s P.S,s P.μ,s P.χ,s P.θ⟩

theorem uSync (P : Data α) (k s t q : α) : U.{u} (fun W v =>
    sync W (paramData P v) (v k) (v s) (v t) (v q)) := by
  unfold sync
  repeat' piece

theorem uSection (P : Data α) (k s t f : α) : U.{u} (fun W v =>
    sectionMem W (paramData P v) (v k) (v s) (v t) (v f)) := by
  unfold sectionMem sync
  repeat' piece

theorem uAd (P : Data α) (n k b : α) : U.{u} (fun W s => admissible W (paramData P s) (s n) (s k) (s b)) := by
  unfold admissible Internal.Record
  repeat' piece

end


local macro "form" : tactic => `(tactic| first
  | refine real _ _ _ _ _ _
  | refine plain (uSection ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _)
  | refine plain (uAd ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _)
  | refine plain (uSync ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _)
  | refine plain (uFlat _ _ _ _ _) | refine plain (uElastic _ _)
  | refine plain (uEntries _ _ _ _ _ _) | refine plain (uLower _ _ _ _ _ _ _)
  | refine plain (uData _ _ _ _ _) | refine plain (uInsert _ _ _ _)
  | refine plain (uSucc _ _) | refine plain (uCut _ _ _) | refine plain (uNode _ _ _ _)
  | refine plain (Uniform.matching _ _ _ _) | refine plain (Uniform.inj _ _ _)
  | refine plain (Uniform.domain _) | refine plain (Uniform.level _ _) | refine plain (Uniform.ord _)
  | refine plain (Uniform.graph _ _) | refine plain (Uniform.gv _ _ _)
  | refine plain (Uniform.mem _ _) | refine plain (Uniform.eq _ _)
  | refine plain (Uniform.get _ _ _)
  | refine plain (valueAt _ _ ?_) | refine plain (getVal _ ?_ ?_)
  | apply Describes.and | apply Describes.all | apply Describes.ex | apply Describes.neg | apply Describes.imp
  | refine plain (Uniform.tmem ?_ ?_) | refine plain (Uniform.teq ?_ ?_)
  | refine Uniform.var _ | refine Uniform.numeral _ | apply Uniform.tpair)

theorem wit (P : Data α) (k f t d i : α) : Describes.{u} (fun W H s =>
    witness W (paramData P s) H (s k) (s f) (s t) (s d) (s i)) := by
  unfold LiftData.witness initialSlots
  repeat' form

theorem atHeight (P : Data α) (k x y t d f i : α) : Describes.{u} (fun W H s =>
    height W (paramData P s) H (s k) (s x) (s y) (s t) (s d) (s f) (s i)) := by
  unfold height
  repeat' first | refine wit ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ | form

theorem support (P : Data α) (k x y t d : α) : Describes.{u} (fun W H s =>
    supported W (paramData P s) H (s k) (s x) (s y) (s t) (s d)) := by
  unfold supported almost
  repeat' first | refine atHeight ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _ | form

theorem before (P : Data α) (k x y t d l a b r e : α) : Describes.{u} (fun W H s =>
    prec W (paramData P s) H (s k) (s x) (s y) (s t) (s d) (s l) (s a) (s b) (s r) (s e)) := by
  unfold prec almost
  repeat' first | refine atHeight ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _
                | refine support ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _
                | refine plain ((Uniform.eq _ _).or (Uniform.mem _ _)) | form

theorem ask (P : Data α) (k x y l n t d r : α) : Describes.{u} (fun W H s =>
    request W (paramData P s) H (s k) (s x) (s y) (s l) (s n) (s t) (s d) (s r)) := by
  unfold request declares
  repeat' first | refine support ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ | form

theorem sectionAssertion (P : Data α) (k x y l n t d : α) : Describes.{u} (fun W H s =>
    sectionTest W (paramData P s) H (s k) (s x) (s y) (s l) (s n) (s t) (s d)) := by
  unfold sectionTest
  repeat' form

theorem exceeds (d l n p k b t c : α) : Describes.{u} (fun W H s =>
    Internal.Exceeds W H (s d) (s l) (s n) (s p) (s k) (s b) (s t) (s c)) := by
  unfold Internal.Exceeds
  repeat' form

theorem advances (P : Data α) (T R q i k x y l n t d : α) : Describes.{u} (fun W H s =>
    transition W (paramData P s) H (s T) (s R) (s q) (s i) (s k) (s x) (s y) (s l) (s n) (s t) (s d)) := by
  unfold transition aboveOmega Internal.pack
  repeat' first | refine before ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _ _ _ _
                | refine exceeds _ _ _ _ _ _ _ _ | form

theorem realization (P : Data α) (x y k L η f t b : α) : Describes.{u} (fun W H s =>
    realized W (paramData P s) H (s x) (s y) (s k) (s L) (s η) (s f) (s t) (s b)) := by
  unfold realized
  repeat' form


/-- The statement moved to the supplier is universal over response nodes,
including ones outside the range of the embedding. -/
def Offers (W : World M) (P : Data M) (H : {B // Hierarchy W B})
    (T Γ R s t n m k l N a c : M) :=
  ∀ q, W.r q R → graphOn W.r q n →
    (∀ j x, graphValue W.r s j x → ∃ w, graphValue W.r q j (W.pair x w)) →
    ∃ κ b r p x τ d, graphValue W.r Γ q (Internal.pack W N κ b) ∧
      request W P H k s t l N κ b r ∧ sectionTest W P H k s t l N κ b ∧
      transition W P H T Γ q n k s t l N κ b ∧
      graphValue W.r q m (W.pair x (Internal.pack W l τ d)) ∧
      insertBeforeLast W k l N p ∧ W.r P.θ τ ∧ Internal.Elastic W l d ∧
      Internal.Exceeds W H P.δ l N p κ b τ d ∧ W.r a b ∧ W.r c b

/-- A consequence of the two tests for every lower comparison at the
specified arities, including records and witnesses new to the iterate. -/
def Reads (W : World M) (P : Data M) (H : {B // Hierarchy W B})
    (s t L L₁ h k l N a c : M) :=
  ∀ κ b p g x η τ d, W.r P.θ κ → W.r a b → W.r c b →
    insertBeforeLast W k l N p → entries W P.S L h k g x →
    Internal.Realizes W H.val η P.δ l x τ d → Internal.Lower W l N p κ b τ d →
    ∃ f, cut W.r f h g ∧ (∃ z, graphValue W.r f h z) ∧
      realized W P H s t k L L₁ f κ b

theorem offers (P : Data α) (T Γ R s t n m k l N a c : α) :
    Describes.{u} (fun W H v => Offers W (paramData P v) H (v T) (v Γ) (v R) (v s) (v t)
      (v n) (v m) (v k) (v l) (v N) (v a) (v c)) := by
  unfold Offers Internal.pack
  repeat' first
    | refine ask ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _ _
    | refine sectionAssertion ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _
    | refine advances ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _ _ _ _ _
    | refine exceeds _ _ _ _ _ _ _ _
    | form

theorem reads (P : Data α) (s t L L₁ h k l N a c : α) :
    Describes.{u} (fun W H v => Reads W (paramData P v) H (v s) (v t) (v L) (v L₁) (v h)
      (v k) (v l) (v N) (v a) (v c)) := by
  unfold Reads
  repeat' first | refine realization ⟨_,_,_,_,_,_,_,_,_,_⟩ _ _ _ _ _ _ _ _ | form

variable {N : Type u} [Nonempty N] {V : World N} {G : {B // Hierarchy V B}}
    (Z : SetTheory.models W.r Core.ZFC) (Z' : SetTheory.models V.r Core.ZFC)
    (dh : Defined W H) (dg : Defined V G)
    {j : M → N} (el : SetTheory.elementary W.r V.r j)

include Z Z' el in
theorem num (i : ℕ) : j (W.num i) = V.num i := by
  obtain ⟨p,hp⟩ := Uniform.numeral.{u} i (id : Fin 1 → Fin 1) 0
  exact (hp V Z' _).mp ((el p (fun _ => W.num i)).mp ((hp W Z _).mpr rfl))

include Z Z' dh dg el

theorem moveOffers {s t a c : M} {n m k : ℕ}
    (h : Offers W P H T Γ R s t (W.num n) (W.num m) (W.num (k+1)) (W.num (k+2))
      (W.num (k+3)) a c) :
    Offers V (image P j) G (j T) (j Γ) (j R) (j s) (j t) (V.num n) (V.num m)
      (V.num (k+1)) (V.num (k+2)) (V.num (k+3)) (j a) (j c) := by
  simp only [← num Z Z' el]
  exact (move Z Z' dh dg el (offers (α := Fin 22) ⟨0,1,2,3,4,5,6,7,8,9⟩
    10 11 12 13 14 15 16 17 18 19 20 21)
    ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,T,Γ,R,s,t,W.num n,W.num m,
      W.num (k+1),W.num (k+2),W.num (k+3),a,c]).mp h

theorem moveReads {s t a c : M} {k : ℕ}
    (h : Reads W P H s t L L₁ (W.num k) (W.num (k+1)) (W.num (k+2)) (W.num (k+3)) a c) :
    Reads V (image P j) G (j s) (j t) (j L) (j L₁) (V.num k) (V.num (k+1))
      (V.num (k+2)) (V.num (k+3)) (j a) (j c) := by
  simp only [← num Z Z' el]
  exact (move Z Z' dh dg el (reads (α := Fin 20) ⟨0,1,2,3,4,5,6,7,8,9⟩
    10 11 12 13 14 15 16 17 18 19)
    ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,s,t,L,L₁,W.num k,
      W.num (k+1),W.num (k+2),W.num (k+3),a,c]).mp h

theorem moveOld {S g x η δ τ d : M} {k : ℕ}
    (h : entries W S L (W.num k) (W.num (k+1)) g x)
    (r : Internal.Realizes W H.val η δ (W.num (k+2)) x τ d) :
    entries V (j S) (j L) (V.num k) (V.num (k+1)) (j g) (j x) ∧
    Internal.Realizes V G.val (j η) (j δ) (V.num (k+2)) (j x) (j τ) (j d) := by
  simp only [← num Z Z' el]
  exact ⟨(move Z Z' dh dg el (plain (uEntries (α := Fin 6) 0 1 2 3 4 5))
    ![S,L,W.num k,W.num (k+1),g,x]).mp h,
    (move Z Z' dh dg el (real (α := Fin 6) 0 1 2 3 4 5) ![η,δ,W.num (k+2),x,τ,d]).mp r⟩
end Formula

/-- The parameters of a standard section assertion are numerals, digits,
letters and finite ordered pairs of those. -/
inductive Small (W : World M) (P : Data M) : M → Prop where
  | low {x} : inV W x P.θ → Small W P x
  | num (i) : Small W P (W.num i)
  | pair {x y} : Small W P x → Small W P y → Small W P (W.pair x y)

theorem Small.inLevel {x κ : M} (s : Small W P x) (F : modelsZF W.r)
    (dk : Domain W κ) (lt : W.r P.θ κ) : inV W x κ := by
  obtain ⟨K,cl⟩ := closedLevel F dk
  induction s with
  | low v => exact inVMono F dk.1 lt v
  | num i => exact (cl.level _).mpr (cl.nat (numNat F i))
  | pair _ _ a b => exact (cl.level _).mpr (cl.pair ((cl.level _).mp a) ((cl.level _).mp b))

section
open ResponseTree.Test
variable {k : ℕ} {s t : M}

theorem smallKey (h : assumptions W P A) {m i v : M} (sq : sync W P m s t q)
    (hi : W.r i m) (g : graphValue W.r q i v) : Small W P v := by
  obtain ⟨x,y,gx,gy,gp⟩ := sq.2.2.2 _ hi
  obtain rfl := vals sq.2.2.1.1 g gp
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨u,ut,xu,_⟩ := bd.2.2.2.2.2.2
  have xt := inVMono (zf h) bd.2.2.1 ut xu
  obtain ⟨o,ho,oc⟩ := bd.1.2
  have oy := (D01_09e1.omega h).2 o ((UP.omegaReal o).mp ho).1 _ (sq.2.1.2 _ _ gy)
  have ot := (D01_09e1.ord bd.2.2.1).1 _ bd.2.2.2.2.1 _ oc
  exact .pair (.low (down (zf h) xt (sq.1.2 _ _ gx)))
    (.low (ordinalInV (zf h) bd.2.2.1 ((D01_09e1.ord bd.2.2.1).1 _ ot _ oy)))

local macro "smallCode" : tactic => `(tactic|
  repeat' first | assumption | apply Small.num | apply Small.pair)

theorem sectionCodes (h : assumptions W P A) (H : {B // Hierarchy W B})
    (sq : sync W P (W.num (k+1)) s t q) (m : ℕ) (hm : m ≤ k+1) :
    ∃ c d, Small W P c ∧ Small W P d ∧
      ∀ {η x κ b}, W.r P.θ κ → ∀ r : Internal.Realizes W H.val η P.δ (W.num (k+3)) x κ b,
        Test.reads (envOf r) q (W.num m) c d := by
  have F := zf h
  induction m with
  | zero => exact ⟨_,_,by smallCode,Small.num 0,fun _ r => zeroReads F (envOf r) q⟩
  | succ m ih =>
    obtain ⟨c,d,sc,sd,rd⟩ := ih (by omega)
    have mk := numMem W (show m < k+1 by omega)
    obtain ⟨key,g⟩ := (sq.2.2.1.1.1.1 _).mp mk
    have sk := smallKey h sq mk g
    have dc : Small W P (digit W (W.num m) key (W.num (m+1))) := by smallCode
    refine ⟨conj W c (meets W (digit W (W.num m) key (W.num (m+1)))),
      disj W d (digit W (W.num m) key (W.num (m+1))),by smallCode,by smallCode,?_⟩
    intro η x κ b tk r
    exact stepReads F sq.2.2.1.1 (W.succ m) g
      (makeUsable h r ((Small.num (W := W) (P := P) m).inLevel F r.1 tk)
        (sk.inLevel F r.1 tk) (numMem W (by omega))) (rd tk r)

theorem readSection (h : assumptions W P A) (H : {B // Hierarchy W B})
    (sq : sync W P (W.num (k+1)) s t q) :
    ∃ a, Small W P a ∧
      (∀ κ b r, request W P H (W.num (k+1)) s t (W.num (k+2)) (W.num (k+3)) κ b r → W.r a b) ∧
      ∀ κ b, W.r P.θ κ → W.r a b →
        sectionTest W P H (W.num (k+1)) s t (W.num (k+2)) (W.num (k+3)) κ b := by
  have F := zf h
  obtain ⟨c,d,sc,sd,rd⟩ := sectionCodes h H sq _ le_rfl
  have zn := numMem W (show 0 < k+3 by omega)
  refine ⟨assertion W c d,by smallCode,?_,?_⟩
  · intro κ b r req
    obtain ⟨η,x,rx,S,f,q',gs,gf,sq',nd,sl⟩ := sectionRealization h req
    obtain rfl := syncEq F sq' sq
    have tx := assertionTest F (rd (requestAdmissible F req).2.2.1 rx) (validSlot F rx zn gs)
    exact rx.mem_iff.mpr ⟨tx.1,(true_iff F tx).mpr (encode F sq'.2.2.1.1 gf nd sl)⟩
  intro κ b tk ab η x rx
  obtain ⟨S,gs,_⟩ := rx.2.2.2.1.2.2 _ zn
  have tx := assertionTest F (rd tk rx) (validSlot F rx zn gs)
  have nm (j : ℕ) : W.r (W.num j) P.ω := by
    induction j with
    | zero => exact zeroNat h
    | succ j ih => exact succNat h ih (W.succ j)
  obtain ⟨f,gf,nd,sl⟩ := decodeNode h (nm _) (W.succ (k+1)) sq
    ((true_iff F tx).mp (rx.mem_iff.mp ab).2)
  exact ⟨S,f,q,gs,gf,sq,nd,sl⟩
end


/-- This formula rules out any larger ordinal in the rank segment.
The last slot will already be identified with the ordinal L. -/
def ceiling (W : World M) (l : M) := W.pair (W.num 7) (topBody W l)

theorem ceilingIff {l n κ b η x a : M} (F : modelsZF W.r) (ln : W.r l n)
    (r : Internal.Realizes W H.val η P.δ n x κ b)
    (g : Internal.Get W x l a) (oa : IsOrdinal W.r a) :
    W.r (ceiling W l) b ↔ Internal.Succ W a η := by
  have E := r.2.2.1.1
  have o := D01_09e1.ord E
  have lt : W.r a η := by
    obtain ⟨w,gw,v⟩ := r.2.2.2.1.2.2 l ln
    rw [getUnique F g gw]
    exact ordLt F ((getUnique F g gw) ▸ oa) v
  have read (y) := bodyIff (S := H.val η) (κ := κ) (δ := P.δ) (y := y) F E ln g
  have eq := evalEq (A := H.val η) (s := W.num 0) (a := ceiling W l) (i := W.num 1)
    F (dValue F n κ P.δ x) (valueUnique F n κ P.δ x) E
  constructor
  · intro mem i
    have ht := (stepAtAll.mp (eq.mp (r.mem_iff.mp mem).2)).2
    rcases ht with ⟨_,all⟩ | ⟨e,_⟩
    · refine ⟨fun hi => ?_,fun e => e.elim (o.1 _ lt _) (fun v => v.symm ▸ lt)⟩
      rcases o.2.2.2.1 i hi a lt with e|e|e
      · exact .inr e
      · exact .inl e
      · exact ((read i).mp (all i (ordinalInV F E hi))
          (ordinalInV F (D01_09c5.asOrd.mpr (ordMember o hi)) e)).elim
    · cases W.num_injective e
  intro succ
  have all (y : M) (hy : inV W y η) : ¬ inV W a y := by
    intro v
    have ay := ordLt F oa v
    exact irreflSet F a (((succ _).mp (ordLt F v.1 hy)).elim
      (fun ya => (D01_09e1.ord oa).1 _ ya _ ay) (fun e => e ▸ ay))
  apply r.mem_iff.mpr
  refine ⟨?_,eq.mpr (stepAtAll.mpr ⟨fun y hy => ⟨_,(read y).mpr (all y hy)⟩,
    .inl ⟨rfl,fun y hy => (read y).mpr (all y hy)⟩⟩)⟩
  have vs : Internal.term W false (Internal.free W n κ none none) (W.num 0)
      (W.pair (W.num 0) l) (W.pair (W.num 0) l) := baseTerm (.inl ⟨_,ln,rfl,_,rfl,rfl⟩)
  apply (renEq F (R := Internal.free W n κ none none)).mpr
  refine .inr (.inr ⟨_,_,rfl,rfl,(renEq F).mpr (.inr (.inl ⟨_,_,_,_,rfl,rfl,?_,?_⟩))⟩)
  · exact deriveAtom fun _ => .inl (.inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,
      termPush F (W.num 0) vs,deriveAtom (fun _ => .inr ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩),rfl⟩))
  exact deriveAtom fun _ => .inl (.inl ⟨rfl,rfl⟩)

theorem certify (h : assumptions W P A) (lt : listing W P T)
    (tops : indiscernibles W P H L L₁) (tree : construction W P H T L L₁ R Γ)
    {m n k : ℕ} (mn : m < n) {s t v : M}
    (ss : Omega.finiteSeq W.r P.X (W.num (k+1)) s)
    (st : Omega.finiteSeq W.r P.ω (W.num (k+1)) t)
    (gt : graphValue W.r T (W.num n) t) (gv : graphValue W.r T (W.num m) v)
    (cv : cut W.r t (W.num k) v) :
    ∃ a c, Small W P a ∧ Small W P c ∧
      Formula.Offers W P H T Γ R s t (W.num n) (W.num m) (W.num (k+1)) (W.num (k+2))
        (W.num (k+3)) a c ∧
      Formula.Reads W P H s t L L₁ (W.num k) (W.num (k+1)) (W.num (k+2)) (W.num (k+3)) a c := by
  obtain ⟨q,sq⟩ := synchronize h ss st
  obtain ⟨a,sa,put,get⟩ := readSection h H sq
  have F := zf h
  have ln := numMem W (show k+2 < k+3 by omega)
  refine ⟨a,ceiling W (W.num (k+2)),sa,by repeat' first | apply Small.num | apply Small.pair,?_,?_⟩
  · intro q qr gq input
    obtain ⟨κ,b,r,p,x,τ,d,val,req,sec,tr,gx,ins,⟨adm,el⟩,exc⟩ :=
      supplierRequest h lt tree mn qr gq ss st gt gv cv input
    refine ⟨κ,b,r,p,x,τ,d,val,req,sec,tr,gx,ins,adm.2.2.1,el,exc,put κ b r req,?_⟩
    obtain ⟨η,y,ry,S,_,_,gs,_⟩ := sectionRealization h req
    obtain ⟨z,gz,_⟩ := ry.2.2.2.1.2.2 _ ln
    obtain ⟨oz,hz⟩ := req.2.2.2.2.2 η y ry z S gz gs
    exact (ceilingIff F ln ry gz oz).mpr hz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dL,_,_,_,_,_,_,sl,_⟩ := tops
  intro κ b p g x η τ d tk ab cb ins old rx low
  have nm (j : ℕ) : W.r (W.num j) P.ω := by
    induction j with
    | zero => exact zeroNat h
    | succ j ih => exact succNat h ih (W.succ j)
  obtain ⟨ν,f,z,w,_,sv,sf,cutF,gw,_,ent,rz,_⟩ :=
    insertKnown W P H A h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (W.succ k) (nm _) (W.succ (k+1))
      (get κ b tk ab) (fun _ _ rv last _ => (ceilingIff F ln rv last dL.1).mp cb) ins old rx low
  rw [succEq F sv sl] at rz
  exact ⟨f,cutF,⟨w,gw⟩,sf,_,_,z,W.succ (k+1),W.succ (k+2),ent,rz⟩

section
variable {h : ℕ} {t : Iteration.FiniteTree.{u} h} {p : ∀ i, (t.M i).X → M}
  {j : ∀ i, M → (t.M i).X}

theorem stepLe {n m} {B S Y : Iteration.Stage.{u}} (a : Iteration.Step n m S B Y) :
    m ≤ n := by
  cases a with
  | pad => exact le_rfl
  | use h => exact h

def GoodEdge {S B Y : Iteration.Stage.{u}} (W : World M) (P : Data M)
    (s : S.X → M) (p : B.X → M) (y : Y.X → M) (e : Iteration.Active S B Y) :=
  RealStep (V := base W) e s p y ∧ W.r P.θ (s e.B.κ) ∧ W.r (s e.B.support) P.δ ∧
    Def₂ W.r (fun x z => ∃ w, p w = x ∧ y (e.map w) = z)

theorem fixedOrdinal (hA : assumptions W P A)
    (r : PrefixAgreement.Rounds W t p) (root : ∀ x, p 0 (j 0 x) = x)
    (coh : ∀ i hi x, (t.step i hi).map (j (t.parent i) x) = j (i+1) x)
    (edges : ∀ i a, t.At i a → GoodEdge W P (p i) (p (t.parent i)) (p (i+1)) a)
    (i : ℕ) (hi : i ≤ h) (x : M) (hx : W.r x P.θ ∨ x = P.θ) : p i (j i x) = x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact root x
    | succ i =>
      have le := stepLe (t.step i hi)
      have prior := ih (t.parent i) (by omega) (by omega)
      rw [← coh i hi]
      apply Eq.trans _ prior
      have step (m : ℕ) (S B Y : Iteration.Stage.{u}) (e : Iteration.Step i m S B Y)
          (s : S.X → M) (v : B.X → M) (y : Y.X → M) (z : B.X)
          (old : v z = x)
          (pad : e.data = none → ∀ u, y (e.map u) = v u)
          (use : ∀ a, e.data = some a → GoodEdge W P s v y a) : y (e.map z) = v z := by
        cases e with
        | pad => exact pad rfl _
        | use _ a =>
          obtain ⟨st,tk,sd,_⟩ := use a rfl
          have ck := (viewMem st.supplier _ _).mpr (show S.r a.B.κ a.B.support by
            rw [← a.supply]; exact a.B.lt)
          have ok := ordMember (ordMember hA.1.1.1 sd) ck
          apply (evaluate st).1
          rw [← viewMem st.parent,old,st.cut]
          exact hx.elim (ok.1 _ tk _) (fun e => e.symm ▸ tk)
      exact step _ _ _ _ (t.step i hi) _ _ _ _ prior (r.1.pads i hi)
        (fun a he => edges i a ⟨hi,he⟩)

theorem fixedRank (hA : assumptions W P A)
    (r : PrefixAgreement.Rounds W t p) (root : ∀ x, p 0 (j 0 x) = x)
    (coh : ∀ i hi x, (t.step i hi).map (j (t.parent i) x) = j (i+1) x)
    (edges : ∀ i a, t.At i a → GoodEdge W P (p i) (p (t.parent i)) (p (i+1)) a)
    (elem : ∀ i, i ≤ h → SetTheory.elementary W.r (t.M i).r (j i))
    (cls : ∀ i, i ≤ h → Def₂ W.r (fun x y => p i (j i x) = y))
    (i : ℕ) (hi : i ≤ h) (θ' : M) (next : Internal.Succ W P.θ θ')
    (x : M) (vx : inV W x θ') : p i (j i x) = x := by
  have F := zf hA
  obtain ⟨a,b,hier⟩ := cumulativeHierarchy.{u}
  have hh := hier W.r F Fin.elim0
  obtain ⟨K,hK,_⟩ := hh.2.2.1 _ (D01_09e1.ord vx.1)
  obtain ⟨w,rw,_⟩ := hh.1.1 x
  have wt := (hh.2.2.2.1 _ K hK).2.2.2.2.2 _ _ rw |>.mp ((inVIff F hh hK x).mp vx)
  have bd : bounds W P := hA.2.2.2.2.2.2.2.2.2
  have d : Def₂ W.r (instanceRel W.r a Fin.elim0) := fun _ _ => drel _ _ _
  exact rootLow (r.1.view i hi) F (elem i hi) (codedMap F _ (cls i hi))
    hA.1.1.1 bd.2.2.2.1 (fixedOrdinal hA r root coh edges i hi)
    hh d rw ((next _).mp wt)
end

section
variable {Y : Iteration.Stage.{u}} {p : Y.X → M} {U : World Y.X} {j : M → Y.X}

theorem asInclusion (F : modelsZF W.r) (vp : View (base W) Y p) (ur : U.r = Y.r)
    (Z : SetTheory.models Y.r Core.ZFC) : TypeArchive.Inclusion U W ⟨p,vp.inj⟩ := by
  have F' : modelsZF Y.r := fun _ h => Z _ (.inr h)
  exact ⟨by rw [ur]; exact F',F,by intro x z; rw [ur]; exact vp.members x z⟩

theorem viewNum (F : modelsZF W.r) (vp : View (base W) Y p) (ur : U.r = Y.r)
    (k : ℕ) : p (U.num k) = W.num k := by
  have mem (x z) : W.r z (p x) ↔ ∃ y, U.r y x ∧ p y = z := by
    rw [ur]; exact vp.members x z
  induction k with
  | zero => exact setExt F fun z => by rw [mem]; simp [U.zero,W.zero]
  | succ k ih =>
    apply setExt F
    intro z
    rw [mem,W.succ,← ih,mem]
    simp only [U.succ,or_and_right,exists_or,exists_eq_left,eq_comm (a := z)]

theorem fixedSmall (h : assumptions W P A) (vp : View (base W) Y p) (ur : U.r = Y.r)
    (Z : SetTheory.models Y.r Core.ZFC) (el : SetTheory.elementary W.r Y.r j)
    (fix : ∀ θ', Internal.Succ W P.θ θ' → ∀ x, inV W x θ' → p (j x) = x)
    {x : M} (s : Small W P x) : p (j x) = x := by
  have F := zf h
  have Z' : SetTheory.models U.r Core.ZFC := ur.symm ▸ Z
  have el' : SetTheory.elementary W.r U.r j := ur.symm ▸ el
  induction s with
  | low v =>
    obtain ⟨b,o,s,l⟩ := D01_09c5.nextOrd F v.1
    exact fix b s _ (inVMono F o l v)
  | num i => rw [Formula.num (zfc h) Z' el',viewNum F vp ur]
  | @pair x y _ _ hx hy =>
    obtain ⟨φ,hφ⟩ := Uniform.pair.{u} (0 : Fin 3) 1 2
    have eq : j (W.pair x y) = U.pair (j x) (j y) :=
      (hφ U Z' _).mp ((el' φ ![x,y,W.pair x y]).mp ((hφ W (zfc h) _).mpr rfl))
    have px : ∀ a b, p (U.pair a b) = W.pair (p a) (p b) :=
      (asInclusion F vp ur Z).pair
    rw [eq,px,hx,hy]

theorem viewCut (F : modelsZF W.r) (vp : View (base W) Y p) (ur : U.r = Y.r)
    (Z : SetTheory.models Y.r Core.ZFC) {k : ℕ} {f g : Y.X}
    (c : cut U.r f (U.num k) g) : cut W.r (p f) (W.num k) (p g) := by
  rw [← viewNum F vp ur k]
  refine ⟨(asInclusion F vp ur Z).graph c.1,?_⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := (vp.members _ _).mp hz
  rw [ur] at c
  exact vp.mem.mpr (c.2 u hu)
end

section
open PreExtender ExtenderTruth ExtenderTruth.Codes
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {S B Y : Iteration.Stage.{u}} {p : B.X → M} {s : S.X → M} {y : Y.X → M}
    {e : Iteration.Active S B Y}

def NamesDef (W : World M) (s : S.X → M) (p : B.X → M) (y : Y.X → M) (e : Iteration.Active S B Y) :=
  Def₂ W.r (fun x z => ∃ f : Fn e.B, ∃ b : e.B.Lg,
    kuratowski W.r (p f.val) (s b.val) x ∧ y (e.repr (name e.F e.rank (f,b))) = z)

/-- Count only parent functions with values in a fixed ordinal below δ.
The encoding and the size estimate are both made in the root. -/
theorem shortImage (h : assumptions W P A)
    (st : RealStep (V := base W) e s p y) (names : NamesDef W s p y e)
    (sd : W.r (s e.B.support) P.δ) {a : B.X} (ad : W.r (p a) P.δ)
    (non : ∃ i, B.r i a) : ¬ setIncl W.r P.δ (y (e.map a)) := by
  intro cov
  have F := zf h
  have cd := h.1.1.1.1 _ sd _ ((viewMem st.supplier _ _).mpr
    (show S.r e.B.κ e.B.support by rw [← e.supply]; exact e.B.lt))
  rw [← st.cut] at cd
  obtain ⟨K,facts⟩ := FixedDelta.facts (P := base W) (zfc h) h.1
  obtain ⟨U,hu,put⟩ := D01_09c1.envelope F facts.closed (facts.incl _ cd) (facts.incl _ ad)
  obtain ⟨V,hv⟩ := power F U
  obtain ⟨C,hc,key⟩ := D01_09c1.envelope F facts.closed (facts.closed.pow hu hv) (facts.incl _ sd)
  let Rel := fun x z => W.r z C ∧ ∃ f : Fn e.B, ∃ b : e.B.Lg,
    kuratowski W.r (p f.val) (s b.val) z ∧ y (e.repr (name e.F e.rank (f,b))) = x
  have all (x) (hx : W.r x P.δ) : ∃ z, Rel x z := by
    obtain ⟨u,mu,rfl⟩ := (st.target.members _ _).mp (cov x hx)
    obtain ⟨i,hi⟩ := non
    obtain ⟨f,b,rfl,into⟩ := bounded e a u mu i hi
    have pf : W.r (p f.val) V := by
      apply (hv _).mpr
      intro z hz
      obtain ⟨w,hw,rfl⟩ := (st.parent.members _ _).mp hz
      obtain ⟨i,hi,t,kt⟩ := (parentGraph e f).2 w hw
      obtain ⟨j,ej⟩ := coord e i hi
      have eq := ((parentGraph e f).1.2 i hi).unique ⟨_,hw,kt⟩ (ej ▸ parentVal e f j)
      exact put _ _ _ (st.parent.mem.mpr hi) (st.parent.mem.mpr (eq.symm ▸ into j)) (st.parent.pair kt)
    have m := (viewMem st.supplier _ _).mpr
      (show S.r b.val e.B.support by rw [← e.supply]; exact b.property)
    exact ⟨_,key _ _ _ pf m (W.pairs _ _),f,b,W.pairs _ _,rfl⟩
  have df : Def₂ W.r Rel := fun i j => (memC W.r j C).and (names j i)
  obtain ⟨g,gg,rg⟩ := Factor.Tree.select F (zfc h _ (.inl rfl)) P.δ Rel df all
  apply D01_09c1.noCover F h.1.1 facts hc
  refine ⟨g,gg,fun x z gx => (rg x z gx).1,?_⟩
  intro x x' z gx gx'
  obtain ⟨_,f,b,k,rfl⟩ := rg x z gx
  obtain ⟨_,f',b',k',rfl⟩ := rg x' z gx'
  obtain ⟨fEq,bEq⟩ := ChangeBase.pairUnique k k'
  rw [show f = f' from Subtype.ext (st.parent.inj fEq),
    show b = b' from Subtype.ext (st.supplier.inj bEq)]

theorem noDrop (F : modelsZF W.r) {j : M → Y.X} (v : View (base W) Y y)
    (el : SetTheory.elementary W.r Y.r j) (df : Def₂ W.r (fun x z => y (j x) = z))
    (x : M) : ¬ W.r (y (j x)) x := by
  have d : D W.r (fun s : Unit → M => ¬ W.r (y (j (s ()))) (s ())) := by
    have e : D W.r (fun s : Unit → M => ∃ z, y (j (s ())) = z ∧ W.r z (s ())) :=
      D.ex ((df (some ()) none).and (D.mem W.r none (some ())))
    apply e.neg.cong
    intro s
    simp
  refine setInduction F (P := fun a => ¬ W.r (y (j a)) a) d ?_ x
  intro a ih m
  exact ih _ m ((viewMem v _ _).mpr ((el (Core.mem (0 : Fin 2) 1) ![y (j a),a]).mp m))

/-- A parent function already has a set graph in the root via the
transitive chart. Apply regularity there to bound its values. -/
theorem boundFunction (h : assumptions W P A) (st : RealStep (V := base W) e s p y)
    (Z : SetTheory.models B.r Core.ZFC) {V : World B.X} (vr : V.r = B.r)
    (cd : W.r (p e.B.cut) P.δ) {d : B.X} (ed : p d = P.δ)
    (f : Fn e.B) (into : ∀ i, B.r (value f i) d) :
    ∃ a, B.r a d ∧ ∀ i, B.r (value f i) a := by
  have gr := parentGraph e f
  have pg : graphOn W.r (p f.val) (p e.B.cut) :=
    (asInclusion (zf h) st.parent vr Z).graph (by rw [vr]; exact gr)
  have bd (x z) (g : graphValue W.r (p f.val) x z) : W.r z P.δ := by
    obtain ⟨i,v,_,rfl,gv⟩ := st.parent.pull g
    have hi := (gr.1.1 i).mpr ⟨_,gv⟩
    obtain ⟨j,ej⟩ := coord e i hi
    rw [(gr.1.2 _ hi).unique gv (ej ▸ parentVal e f j),← ed]
    exact st.parent.mem.mpr (into j)
  have inac := (WoodinSize.size _ (zfc h) _ h.1).1
  let _ := Core.interpret W.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    FirstOrder.Language.Formula.realize_inf] at inac
  have reg := ((cofinalRealize W.r (fun _ => P.δ) () ()).2.2.mp inac.1.1).2
  obtain ⟨o,ho,od⟩ := h.1.2.1
  obtain ⟨z,hz,hb⟩ := shortSequenceBound W.r (zf h) (zfc h _ (.inl rfl))
    P.δ o h.1.1 ho (h.1.1.1.1 _ od) reg _ _ cd pg bd
  rw [← ed] at hz
  obtain ⟨a,ha,rfl⟩ := (st.parent.members _ _).mp hz
  exact ⟨a,ha,fun i => st.parent.mem.mp (hb _ _ (st.parent.graph (parentVal e f i)))⟩

theorem preserveDelta (h : assumptions W P A) (st : RealStep (V := base W) e s p y)
    (names : NamesDef W s p y e) (sd : W.r (s e.B.support) P.δ)
    (Z : SetTheory.models B.r Core.ZFC) {V : World B.X} (vr : V.r = B.r)
    {j : M → B.X} (el : SetTheory.elementary W.r B.r j) (ed : p (j P.δ) = P.δ)
    (df : Def₂ W.r (fun x z => y (e.map (j x)) = z)) : y (e.map (j P.δ)) = P.δ := by
  have F := zf h
  have ej : SetTheory.elementary W.r Y.r (e.map ∘ j) :=
    fun φ v => (el φ v).trans (FiniteClosure.activeElementary e φ _)
  have od := h.1.1.1
  have io := (ordinalRealize Y.r (fun _ => e.map (j P.δ)) ()).2.1.mp
    ((ej (Core.ordinal (0 : Fin 1)) (fun _ => P.δ)).mp (D01_09c5.asOrd.mpr od))
  have oj : isOrdSet W.r (y (e.map (j P.δ))) := st.target.ord F io
  rcases (ordinalComparison W.r F _ _ oj od).1 with m|eq|m
  · exact (noDrop F st.target ej df _ m).elim
  · exact eq
  have cd : W.r (p e.B.cut) P.δ := by
    rw [st.cut]
    exact od.1 _ sd _ ((viewMem st.supplier _ _).mpr
      (show S.r e.B.κ e.B.support by rw [← e.supply]; exact e.B.lt))
  obtain ⟨u,hu,eu⟩ := (st.target.members _ _).mp m
  have hd := (viewMem st.parent e.B.cut (j P.δ)).mp (by rwa [ed])
  obtain ⟨f,b,rfl,into⟩ := bounded e _ _ hu _ hd
  obtain ⟨a,ha,bd⟩ := boundFunction h st Z vr cd ed f into
  have lt : W.r P.δ (y (e.map a)) := by
    rw [← eu,viewMem st.target]
    apply (e.iso (Core.mem (0 : Fin 2) 1)
      ![name e.F e.rank (f,b),name e.F e.rank (e.const a,⟨e.B.κ,e.B.lt⟩)]).mp
    apply ((laws e.fragment e.F e.rank).member _ _).mpr
    apply (memIff e.fragment e.F _ _).mpr
    apply (bigTrue e.F).mono
    intro w _
    change e.B.s (value f (w b)) (value (e.const a) (w ⟨e.B.κ,e.B.lt⟩))
    rw [e.parent,e.constant]
    exact bd _
  have ad : W.r (p a) P.δ := by rw [← ed]; exact st.parent.mem.mpr ha
  have oa : isOrdSet B.r a := ordMember
    ((ordinalRealize B.r (fun _ => j P.δ) ()).2.1.mp
      ((el (Core.ordinal (0 : Fin 1)) (fun _ => P.δ)).mp (D01_09c5.asOrd.mpr od))) ha
  have oa' := (ordinalRealize Y.r (fun _ => e.map a) ()).2.1.mp
    ((FiniteClosure.activeElementary e (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
      ((ordinalRealize B.r (fun _ => a) ()).2.1.mpr oa))
  obtain ⟨i,_⟩ := (bigTrue e.F).point
  exact (shortImage h st names sd ad ⟨_,bd (i b)⟩ ((st.target.ord F oa').1 _ lt)).elim
end

/-- Bundle the dependent data so that agreement of two stages can be
used at once for their membership, charts, and iteration maps. -/
structure Vertex (M : Type u) where
  obj : Iteration.Stage.{u}
  p : obj.X → M
  j : M → obj.X

structure Edge (M : Type u) (i : ℕ) where
  a : ℕ
  s : Vertex M
  b : Vertex M
  y : Vertex M
  step : Iteration.Step i a s.obj b.obj y.obj

section
variable {h : ℕ} (t : Iteration.FiniteTree.{u} h) (p : ∀ i, (t.M i).X → M)
    (j : ∀ i, M → (t.M i).X)
def point (i : ℕ) : Vertex M := ⟨t.M i,p i,j i⟩
def piece (i : ℕ) (hi : i < h) : Edge M i :=
  ⟨t.parent i,point t p j i,point t p j (t.parent i),point t p j (i+1),t.step i hi⟩
end

structure Vertex.Valid (W : World M) (P : Data M) (v : Vertex M) : Prop where
  view : View (base W) v.obj v.p
  zfc : SetTheory.models v.obj.r Core.ZFC
  domain : D W.r (fun s : Unit → M => ∃ x, v.p x = s ())
  elem : SetTheory.elementary W.r v.obj.r v.j
  classes : Def₂ W.r (fun x z => v.p (v.j x) = z)
  delta : v.p (v.j P.δ) = P.δ

structure Edge.Valid (W : World M) (P : Data M) {i} (e : Edge M i) : Prop where
  coherent : ∀ x, e.step.map (e.b.j x) = e.y.j x
  pads : e.step.data = none → ∀ x, e.y.p (e.step.map x) = e.b.p x
  active : (∃ c, e.step.data = some c) ↔ 0 < i
  act : ∀ c, e.step.data = some c → GoodEdge W P e.s.p e.b.p e.y.p c ∧
    c.Nice ∧ NamesDef W e.s.p e.b.p e.y.p c

def Edge.Event {i} (e : Edge M i) (κ ρ : M) :=
  ∃ c, e.step.data = some c ∧ e.s.p c.B.κ = κ ∧ e.s.p c.B.support = ρ

omit [Nonempty M] in
theorem Vertex.charts {v w : Vertex M} (eq : v = w) : HEq v.p w.p := by cases eq; rfl
omit [Nonempty M] in
theorem Vertex.maps {v w : Vertex M} (eq : v = w) : HEq v.j w.j := by cases eq; rfl
omit [Nonempty M] in
theorem Edge.eqStep {i} {e d : Edge M i} (eq : e = d) : HEq e.step d.step := by cases eq; rfl
omit [Nonempty M] in
theorem Edge.unpack {i} {e d : Edge M i} (eq : e = d)
    (c : Iteration.Active d.s.obj d.b.obj d.y.obj) (hc : d.step.data = some c) :
    ∃ b, e.step.data = some b ∧ HEq b c ∧ HEq b.map c.map := by
  cases eq
  exact ⟨c,hc,HEq.rfl,HEq.rfl⟩

section
variable {n a : ℕ} (D : Prefix W P n) {Y : Iteration.Stage.{u}}
    (e : Iteration.Active (D.t.M (2*n)) (D.t.M a) Y) (y : Y.X → M)

def newPoint : Vertex M := ⟨Y,y,e.map ∘ D.j a⟩
def newPiece (ha : a < 2*n) : Edge M (2*n) :=
  ⟨a,point D.t D.p D.j (2*n),point D.t D.p D.j a,newPoint D e y,.use ha.le e⟩

theorem appendDiagram (ha : a < 2*n) :
    ∃ (t : Iteration.FiniteTree.{u} (2*n+1)) (p : ∀ i, (t.M i).X → M)
      (j : ∀ i, M → (t.M i).X),
    (∀ i, i ≤ 2*n → point t p j i = point D.t D.p D.j i) ∧
    point t p j (2*n+1) = newPoint D e y ∧
    (∀ i (hi : i < 2*n), piece t p j i (Nat.lt_succ_of_lt hi) = piece D.t D.p D.j i hi) ∧
    piece t p j (2*n) (Nat.lt_succ_self _) = newPiece D e y ha := by
  let v (i : ℕ) := if i ≤ 2*n then point D.t D.p D.j i else newPoint D e y
  let parent (i : ℕ) := if i < 2*n then D.t.parent i else a
  let expected (i : ℕ) (hi : i < 2*n+1) : Edge M i :=
    if l : i < 2*n then piece D.t D.p D.j i l else (show 2*n = i by omega) ▸ newPiece D e y ha
  have old (i) (hi : i ≤ 2*n) : v i = point D.t D.p D.j i := ite_eq_left hi
  have last : v (2*n+1) = newPoint D e y := ite_eq_right (by omega)
  have move (i) (hi : i < 2*n+1) :
      ∃ f : Iteration.Step i (parent i) (v i).obj (v (parent i)).obj (v (i+1)).obj,
        (⟨parent i,v i,v (parent i),v (i+1),f⟩ : Edge M i) = expected i hi := by
    by_cases l : i < 2*n
    · have par := stepLe (D.t.step i l)
      have ep : parent i = D.t.parent i := ite_eq_left l
      rw [ep, old i l.le, old (D.t.parent i) (par.trans l.le), old (i+1) l]
      simp only [expected,dite_eq_left l]
      exact ⟨D.t.step i l,rfl⟩
    · obtain rfl : i = 2*n := by omega
      have ep : parent (2*n) = a := ite_eq_right l
      rw [ep, old (2*n) le_rfl, old a ha.le, last]
      simp only [expected,dite_eq_right l]
      exact ⟨.use ha.le e,rfl⟩
  choose f hf using move
  refine ⟨⟨fun i => (v i).obj,parent,f⟩,fun i => (v i).p,fun i => (v i).j,old,last,?_,?_⟩
  · intro i hi
    simpa only [expected,dite_eq_left hi] using! hf i (Nat.lt_succ_of_lt hi)
  · simpa only [expected,dite_eq_right (Nat.lt_irrefl _)] using! hf (2*n) (Nat.lt_succ_self _)


theorem extendDiagram (h : assumptions W P A) (hD : PrefixAgreement.Rounds W D.t D.p)
    (ha : a < 2*n) (vY : Vertex.Valid W P (newPoint D e y))
    (good : GoodEdge W P (D.p (2*n)) (D.p a) y e) (nice : e.Nice)
    (names : NamesDef W (D.p (2*n)) (D.p a) y e)
    (inc : ∀ j c, D.t.At j c → W.r (D.p j c.B.support) (D.p (2*n) e.B.support))
    (jump : ∃ c, D.t.At a c ∧ W.r (D.p (2*n) e.B.κ) (D.p a c.B.support)) :
    ∃ C : Extension W P D, point C.t C.p C.j (2*n+1) = newPoint D e y ∧
      C.t.parent (2*n) = a ∧ C.t.M (2*n+1) = Y ∧
      HEq (C.p (2*n+1)) y ∧ HEq (C.j (2*n+1)) (e.map ∘ D.j a) ∧
      ∃ c, C.t.At (2*n) c ∧ HEq c e ∧ HEq c.map e.map := by
  obtain ⟨t,p,j,old,last,prior,final⟩ := appendDiagram D e y ha
  have vp (i) (hi : i ≤ 2*n+1) : Vertex.Valid W P (point t p j i) := by
    by_cases l : i ≤ 2*n
    · rw [old i l]
      exact ⟨D.view i l,hD.1.zfc i l,D.domains i l,D.elem i l,D.classes i l,D.delta i l⟩
    · obtain rfl : i = 2*n+1 := by omega
      rwa [last]
  have ep (i) (hi : i < 2*n+1) : Edge.Valid W P (piece t p j i hi) := by
    by_cases l : i < 2*n
    · rw [prior i l]
      refine ⟨D.coherent i l,hD.1.pads i l,⟨?_,?_⟩,?_⟩
      · rintro ⟨c,hc⟩
        exact (hD.2 i l).mp ⟨c,l,hc⟩
      · intro pos
        obtain ⟨c,hc⟩ := (hD.2 i l).mpr pos
        exact ⟨c,hc.choose_spec⟩
      · intro c hc
        exact ⟨D.steps i c ⟨l,hc⟩,hD.1.nice i c ⟨l,hc⟩,hD.1.names i c ⟨l,hc⟩⟩
    · obtain rfl : i = 2*n := by omega
      rw [final]
      refine ⟨fun _ => rfl,fun eq => ?_,⟨fun _ => by omega,fun _ => ⟨e,rfl⟩⟩,?_⟩
      · cases eq
      · intro c hc
        have eq : e = c := Option.some.inj hc
        subst c
        exact ⟨good,nice,names⟩
  have oldAt (i) (hi : i < 2*n) (c : t.Act i) (hc : t.At i c) :
      ∃ d, D.t.At i d ∧ D.p i d.B.κ = p i c.B.κ ∧ D.p i d.B.support = p i c.B.support := by
    have ev : (piece t p j i (Nat.lt_succ_of_lt hi)).Event (p i c.B.κ) (p i c.B.support) :=
      ⟨c,hc.choose_spec,rfl,rfl⟩
    rw [prior i hi] at ev
    obtain ⟨d,hd,b⟩ := ev
    exact ⟨d,⟨hi,hd⟩,b⟩
  have newAt (i) (c : D.t.Act i) (hc : D.t.At i c) :
      ∃ d, t.At i d ∧ p i d.B.support = D.p i c.B.support := by
    have ev : (piece D.t D.p D.j i hc.choose).Event (D.p i c.B.κ) (D.p i c.B.support) :=
      ⟨c,hc.choose_spec,rfl,rfl⟩
    rw [← prior i hc.choose] at ev
    obtain ⟨d,hd,_,b⟩ := ev
    exact ⟨d,⟨Nat.lt_succ_of_lt hc.choose,hd⟩,b⟩
  have finalAt (c) (hc : t.At (2*n) c) :
      D.p (2*n) e.B.κ = p (2*n) c.B.κ ∧ D.p (2*n) e.B.support = p (2*n) c.B.support := by
    have ev : (piece t p j (2*n) (Nat.lt_succ_self _)).Event
        (p (2*n) c.B.κ) (p (2*n) c.B.support) := ⟨c,hc.choose_spec,rfl,rfl⟩
    rw [final] at ev
    obtain ⟨d,hd,b⟩ := ev
    have eq : e = d := Option.some.inj hd
    subst d
    exact b
  have parents (i) (hi : i < 2*n) : t.parent i = D.t.parent i := congrArg Edge.a (prior i hi)
  have par : t.parent (2*n) = a := congrArg Edge.a final
  have root (x) : p 0 (j 0 x) = x :=
    (congrArg (fun v : Vertex M => v.p (v.j x)) (old 0 (Nat.zero_le _))).trans (D.root x)
  have act (i c) (hc : t.At i c) := (ep i hc.choose).act c hc.choose_spec
  have hist : PrefixAgreement.Rounds W t p := by
    refine ⟨⟨fun x => ⟨_,root x⟩,fun i hi => (vp i hi).view,fun i hi => (vp i hi).zfc,
      fun i hi => (vp i hi).domain,fun i hi => (ep i hi).pads,
      fun i c hc => (act i c hc).1.1,fun i c hc => (act i c hc).2.1,
      fun i c hc => (act i c hc).2.2,?_,?_⟩,?_⟩
    · intro l k lt c d hc hd
      have hk : k < 2*n+1 := hd.choose
      obtain ⟨c',hc',_,ec⟩ := oldAt l (by omega) c hc
      rw [← ec]
      by_cases le : k < 2*n
      · obtain ⟨d',hd',_,ed⟩ := oldAt k le d hd
        rw [← ed]
        exact hD.1.increasing l k lt c' d' hc' hd'
      · obtain rfl : k = 2*n := by omega
        rw [← (finalAt d hd).2]
        exact inc l c' hc'
    · intro k d hd pk
      by_cases le : k < 2*n
      · obtain ⟨d',hd',ed,_⟩ := oldAt k le d hd
        rw [parents k le] at pk
        obtain ⟨l,pl,lk,c,hc,first,lt⟩ := hD.1.jump k d' hd' pk
        obtain ⟨c',hc',ec⟩ := newAt l c hc
        refine ⟨l,(parents k le).le.trans pl,lk,c',hc',?_,by rwa [ec,← ed]⟩
        intro r pr rl b hb
        obtain ⟨b',hb',_⟩ := oldAt r (rl.trans (lk.trans le)) b hb
        exact first r ((parents k le).ge.trans pr) rl b' hb'
      · have hk : k < 2*n+1 := hd.choose
        obtain rfl : k = 2*n := by omega
        obtain ⟨c,hc,lt⟩ := jump
        obtain ⟨c',hc',ec⟩ := newAt a c hc
        exact ⟨a,par.le,ha,c',hc',fun _ l r => (Nat.not_lt_of_le (par.ge.trans l) r).elim,
          by rwa [ec,← (finalAt d hd).1]⟩
    · intro i hi
      constructor
      · rintro ⟨c,hc⟩
        exact (ep i hi).active.mp ⟨c,hc.choose_spec⟩
      · intro pos
        obtain ⟨c,hc⟩ := (ep i hi).active.mpr pos
        exact ⟨c,hi,hc⟩
  have coh : ∀ i hi x, (t.step i hi).map (j (t.parent i) x) = j (i+1) x :=
    fun i hi => (ep i hi).coherent
  have steps : ∀ i c, t.At i c → GoodEdge W P (p i) (p (t.parent i)) (p (i+1)) c :=
    fun i c hc => (act i c hc).1
  have pad (hi) : (t.step 0 hi).data = none := by
    cases eq : (t.step 0 hi).data with
    | none => rfl
    | some c => exact ((Nat.lt_irrefl 0) ((hist.2 0 hi).mp ⟨c,hi,eq⟩)).elim
  obtain ⟨nt,mt,_⟩ := PrefixAgreement.presentation W (zfc h) t p hist.1
  have fx := fixedRank h hist root coh steps (fun i hi => (vp i hi).elem)
    (fun i hi => (vp i hi).classes)
  let C : Extension W P D := ⟨t,p,j,fun i hi => congrArg Vertex.obj (old i hi),
    fun i hi => Vertex.charts (old i hi),fun i hi => Vertex.maps (old i hi),
    parents,fun i hi => Edge.eqStep (prior i hi),hist,nt,mt,root,pad,
    fun i hi => (vp i hi).elem,fun i hi => (vp i hi).classes,
    fun i hi => codedMap (zf h) _ (vp i hi).classes,steps,coh,fun i hi => (vp i hi).delta,fx⟩
  obtain ⟨c,hc,ec,mc⟩ := Edge.unpack final e rfl
  exact ⟨C,last,par,congrArg Vertex.obj last,Vertex.charts last,Vertex.maps last,
    c,⟨Nat.lt_succ_self _,hc⟩,ec,mc⟩
end

theorem rootWorld {B : Iteration.Stage.{u}} {p : B.X → M} {j : M → B.X}
    (vp : View (base W) B p) (inv : ∀ x, p (j x) = x) :
    ∃ U : World B.X, U.r = B.r := by
  refine ⟨⟨B.r,fun x y => j (W.pair (p x) (p y)),j ∘ W.num,?_,?_,?_⟩,rfl⟩
  · intro x y
    obtain ⟨a,ha,b,hb,hc⟩ := W.pairs (p x) (p y)
    refine ⟨j a,vp.twoEq.mpr ?_,j b,vp.twoEq.mpr ?_,vp.twoEq.mpr ?_⟩
    · rwa [inv]
    · rwa [inv]
    · rwa [inv,inv,inv]
  · intro a
    rw [← viewMem vp,Function.comp_apply,inv]
    exact W.zero _
  · intro n a
    rw [← viewMem vp,← viewMem vp,← vp.inj.eq_iff]
    simp only [Function.comp_apply,inv,W.succ]

section
variable {N : Type u} [Nonempty N] {U : World N}
    (Z : SetTheory.models W.r Core.ZFC) (Z' : SetTheory.models U.r Core.ZFC)
    {j : M → N} (el : SetTheory.elementary W.r U.r j)
include Z Z' el

theorem moveValue {g i x} (v : graphValue W.r g i x) : graphValue U.r (j g) (j i) (j x) := by
  obtain ⟨φ,hφ⟩ := Uniform.gv.{u} (0 : Fin 3) 1 2
  exact (hφ U Z' _).mp ((el φ ![g,i,x]).mp ((hφ W Z _).mpr v))

theorem movePair (x y) : j (W.pair x y) = U.pair (j x) (j y) := by
  obtain ⟨φ,hφ⟩ := Uniform.pair.{u} (0 : Fin 3) 1 2
  exact (hφ U Z' _).mp ((el φ ![x,y,W.pair x y]).mp ((hφ W Z _).mpr rfl))

theorem moveMember {x y} (m : W.r x y) : U.r (j x) (j y) := by
  obtain ⟨φ,hφ⟩ := Uniform.mem.{u} (0 : Fin 2) 1
  exact (hφ U Z' _).mp ((el φ ![x,y]).mp ((hφ W Z _).mpr m))
end

theorem padDiagram : padExpected.{u} := by
  intro M _ W P H dh A h T L L₁ R Γ lt tops tree D hD
  let t : Iteration.FiniteTree.{u} 1 :=
    ⟨fun _ => D.t.M 0,id,fun _ _ => .pad (D.t.M 0)⟩
  let p : ∀ i, (t.M i).X → M := fun _ => D.p 0
  let j : ∀ i, M → (t.M i).X := fun _ => D.j 0
  have empty (i c) (hc : t.At i c) : False := by
    obtain ⟨_,eq⟩ := hc
    cases eq
  have hist : PrefixAgreement.Rounds W t p := by
    refine ⟨⟨hD.1.root,fun _ _ => hD.1.view 0 le_rfl,fun _ _ => hD.1.zfc 0 le_rfl,
      fun _ _ => hD.1.domain 0 le_rfl,fun _ _ _ _ => rfl,
      fun i c hc => (empty i c hc).elim,fun i c hc => (empty i c hc).elim,
      fun i c hc => (empty i c hc).elim,fun i _ _ c _ hc => (empty i c hc).elim,
      fun i c hc => (empty i c hc).elim⟩,?_⟩
    intro i hi
    exact ⟨fun ⟨c,hc⟩ => (empty i c hc).elim,fun _ => by omega⟩
  obtain ⟨nt,mt,_⟩ := PrefixAgreement.presentation W (zfc h) t p hist.1
  let C : Extension W P D := ⟨t,p,j,
    (by
        intro i hi
        obtain rfl : i = 0 := by omega
        rfl),
    (by
        intro i hi
        obtain rfl : i = 0 := by omega
        rfl),
    (by
        intro i hi
        obtain rfl : i = 0 := by omega
        rfl),
    (by intro i hi; omega),(by intro i hi; omega),hist,nt,mt,D.root,fun _ => rfl,
    fun _ _ => D.elem 0 le_rfl,fun _ _ => D.classes 0 le_rfl,
    fun _ _ => codedMap (zf h) _ (D.classes 0 le_rfl),fun i c hc => (empty i c hc).elim,
    fun _ _ _ => rfl,fun _ _ => D.root _,fun _ _ _ _ x _ => D.root x⟩
  obtain ⟨U,ur⟩ := rootWorld (D.view 0 le_rfl) D.root
  have Z := zfc h
  have Z' : SetTheory.models U.r Core.ZFC := by rw [ur]; exact hD.1.zfc 0 le_rfl
  have el : SetTheory.elementary W.r U.r (D.j 0) := by rw [ur]; exact D.elem 0 le_rfl
  obtain ⟨G,dg⟩ := D01_09e1.available U Z'
  obtain ⟨κ,b,_,val,_,real,_⟩ := root_conditional W P H A h T L L₁ R Γ lt tops tree
  refine ⟨C,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,U,ur,U,ur,G,dg,D.j 0 κ,D.j 0 b,
    D.j 0 κ,D.j 0 b,?_,?_,rfl,rfl,?_⟩
  · rw [← Formula.num Z Z' el]
    exact moveMember Z Z' el tree.choose_spec.2.2.1
  · have g := moveValue Z Z' el val
    simp only [Internal.pack,movePair Z Z' el,Formula.num Z Z' el] at g
    exact g
  · rw [← Formula.num Z Z' el]
    exact (Formula.move Z Z' dh dg el
      (Formula.realization (α := Fin 18) ⟨0,1,2,3,4,5,6,7,8,9⟩ 10 11 12 13 14 15 16 17)
      ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,W.num 0,W.num 0,W.num 0,
        L,L₁,W.num 0,κ,b]).mp real

/-- At a standard finite length all the indices in the image of the
sequence are images of indices, even for nonstandard models. -/
theorem inputAtImage {N : Type u} [Nonempty N] {U : World N}
    (Z : SetTheory.models W.r Core.ZFC) (Z' : SetTheory.models U.r Core.ZFC)
    {j : M → N} (el : SetTheory.elementary W.r U.r j)
    {s : M} {k : ℕ} {q : N} (ss : graphOn W.r s (W.num k))
    (input : ∀ i x, graphValue W.r s i x → ∃ w, graphValue U.r q (j i) (U.pair (j x) w)) :
    ∀ i x, graphValue U.r (j s) i x → ∃ w, graphValue U.r q i (U.pair x w) := by
  obtain ⟨φ,hφ⟩ := Uniform.graph.{u} (0 : Fin 2) 1
  have gs : graphOn U.r (j s) (j (W.num k)) :=
    (hφ U Z' _).mp ((el φ ![s,W.num k]).mp ((hφ W Z _).mpr ss))
  rw [Formula.num Z Z' el] at gs
  intro i x gx
  obtain ⟨l,rfl⟩ := numIndex ((gs.1.1 i).mpr ⟨x,gx⟩)
  obtain ⟨z,gz⟩ := (ss.1.1 _).mp (numMem W l.isLt)
  have gz' := moveValue Z Z' el gz
  rw [Formula.num Z Z' el] at gz'
  rw [vals gs gx gz',← Formula.num Z Z' el]
  exact input _ _ gz

omit [Nonempty M] in
theorem imageEquality {v w : Vertex M} (eq : v = w) (x : M)
    (fx : v.p (v.j x) = x) : w.p (w.j x) = x := by
  cases eq
  exact fx

theorem positive_conditional (prepare : OddBase.Expected.prepare.{u})
    (build : OddCollapse.Expected.build.{u}) (identify : OddLower.Expected.identify.{u}) :
    positiveExpected.{u} := by
  intro M _ W P H dh A h T L L₁ R Γ lt tops tree n m k mn s t v ss st gt gv cv D hD
    i a E B U V ur vr q qr gq input F dF g τ d η _ old prev above
  have hi : i ≤ 2*n := le_rfl
  have ha : a < 2*n := by dsimp [a]; omega
  have vE := D.view i hi
  have vB := D.view a ha.le
  have ZW := zfc h
  have ZU : SetTheory.models U.r Core.ZFC := by rw [ur]; exact hD.1.zfc i hi
  have ZV : SetTheory.models V.r Core.ZFC := by rw [vr]; exact hD.1.zfc a ha.le
  have FU : modelsZF U.r := fun _ h => ZU _ (.inr h)
  have elU : SetTheory.elementary W.r U.r (D.j i) := by rw [ur]; exact D.elem i hi
  obtain ⟨I,dI⟩ := D01_09e1.available U ZU
  obtain ⟨c₀,c₁,sc₀,sc₁,offers,reads⟩ := certify h lt tops tree mn ss st gt gv cv
  obtain ⟨κ,b,r,p,x,σ,c,val,req,test,tr,gx,ins,ts,elastic,exc,ab,cb⟩ :=
    Formula.moveOffers ZW ZU dh dI elU offers q qr gq (inputAtImage ZW ZU elU ss.1 input)
  refine ⟨κ,b,val,⟨I,dI,⟨r,req⟩,test,tr⟩,?_⟩
  obtain ⟨x',w,gx',ew⟩ := prev
  have ep := (U.pair_injective (vals gq gx gx')).2
  rw [← ep] at ew
  obtain ⟨es,ec⟩ := fieldsAgree (zf h) vE vB ur vr ew
  have adm := requestAdmissible FU req
  obtain ⟨β,bd,bound⟩ := strengthBound h D
  have bd' : U.r β (D.j i P.δ) := by rw [ur]; exact bd
  obtain ⟨π,code,l,pl,X,small,cp,bs,ls,ia,strength,z,ch⟩ :=
    supply_conditional U ZU I (k+1) (D.j i P.δ) κ b σ c p β ins elastic exc adm.2.2.2 bd'
  have dx : D.p i X.B.κ = D.p a τ := by rw [cp,es]
  have thE := fixedOrdinal h hD D.root D.coherent D.steps i hi P.θ (.inr rfl)
  have tx : W.r P.θ (D.p i X.B.κ) := by
    rw [cp,← thE,viewMem vE,← ur]
    exact ts
  have sx := supportBelow FU X small
  rw [ur] at bs sx
  have sd : W.r (D.p i X.B.support) P.δ := by
    rw [← D.delta i hi,viewMem vE]
    exact sx
  have inc (j) (_ : j < i) (u) (hu : D.t.At j u) := bound _ bs sx j u hu
  have gap : aboveOmega U κ X.B.support := ⟨l,pl.1,pl.2.1,ls⟩
  obtain ⟨D'⟩ := prepare W P A h n m mn D hD U V ur vr ZU ZV τ above X dx small tx sd inc ia strength
  obtain ⟨Y,e,y,eB,eF,eE,step,nice,eg,ek,esup,cutE,dm,dy,names,ZY,crit,jump,inc',Z,zr⟩ :=
    build W P A h n m mn D hD U V ur vr ZU ZV τ above X dx small tx sd inc ia strength D'
  obtain ⟨u,ent,rx⟩ := old
  have ZZ : SetTheory.models Z.r Core.ZFC := by rw [zr]; exact ZY
  have FZ : modelsZF Z.r := fun _ h => ZZ _ (.inr h)
  obtain ⟨K,b',eK,eb,low⟩ := identify W ZW P n m mn D hD U V ur vr τ X D' Y e y eB eF eE
    step names dy Z zr ZZ d c ec.symm k π κ b z rx.record gap (by rwa [cp])

  have tc : W.r P.θ (D.p i e.B.κ) := by rw [ek]; exact tx
  have sd' : W.r (D.p i e.B.support) P.δ := by rw [esup]; exact sd
  have incAll (j c) (hc : D.t.At j c) := inc' j hc.choose c hc
  have below (b) (hb : D.t.At a b) : W.r (D.p i e.B.κ) (D.p a b.B.support) := by
    obtain ⟨b',hb',lt⟩ := jump
    have eq : b = b' := Option.some.inj (hb.choose_spec.symm.trans hb'.choose_spec)
    subst b
    exact lt
  have elt : SetTheory.elementary B.r Y.r e.map := FiniteClosure.activeElementary e
  let J := e.map ∘ D.j a
  have elJ : SetTheory.elementary W.r Y.r J :=
    fun φ v => (D.elem a ha.le φ v).trans (elt φ _)
  have dj : Def₂ W.r (fun x z => y (J x) = z) := composeDef vB (D.classes a ha.le) dm
  have delta : y (J P.δ) = P.δ := preserveDelta h step names sd'
    (hD.1.zfc a ha.le) vr (D.elem a ha.le) (D.delta a ha.le) dj
  have vY : Vertex.Valid W P (newPoint D e y) := ⟨step.target,ZY,dy,elJ,dj,delta⟩
  obtain ⟨C,endEq,extended⟩ := extendDiagram D e y h hD ha vY ⟨step,tc,sd',dm⟩ nice names incAll jump
  refine ⟨Y,e,y,⟨C,extended⟩,crit,incAll,below,step,nice,by rw [eg]; exact small,cutE,
    by rw [esup]; exact gap,tc,sd',
    fun j b hb => viewSmaller (D.view j hb.choose.le) vE (incAll j b hb),
    fun b hb => viewSmaller vE vB (below b hb),elt,dm,dy,delta,
    codedMap (zf h) _ dj,Z,zr,?_⟩
  obtain ⟨G,dG⟩ := D01_09e1.available Z ZZ
  have elZ : SetTheory.elementary W.r Z.r J := by rw [zr]; exact elJ
  have elV : SetTheory.elementary V.r Z.r e.map := by rw [vr,zr]; exact elt
  obtain ⟨ent',rx'⟩ := Formula.moveOld ZV ZZ dF dG elV ent rx
  rw [code] at ins
  have insZ := moveInsertion FU FZ ins
  have lowZ := lowerCode FZ low
  have thY : y (J P.θ) = P.θ := imageEquality endEq _ (fixedOrdinal h C.history C.root
    C.coherent C.steps (2*n+1) le_rfl P.θ (.inr rfl))
  have tk : Z.r (J P.θ) K := by
    rw [zr,← viewMem step.target,thY,eK,← thE,viewMem vE,← ur]
    exact adm.2.2.1
  have fixE := fixedRank h hD D.root D.coherent D.steps D.elem D.classes i hi
  have fixY (θ') (next : Internal.Succ W P.θ θ') (x) (vx : inV W x θ') : y (J x) = x :=
    imageEquality endEq x (C.fixed (2*n+1) le_rfl θ' next x vx)
  have testMem (x) (sx : Small W P x) (mx : U.r (D.j i x) b) : Z.r (J x) b' := by
    have ex := fixedSmall h vE ur (hD.1.zfc i hi) (D.elem i hi) fixE sx
    have ex' := fixedSmall h step.target zr ZY elJ fixY sx
    rw [zr,← viewMem step.target,ex',eb,← ex,viewMem vE,← ur]
    exact mx
  obtain ⟨f,cutF,gvF,real⟩ := Formula.moveReads ZW ZZ dh dG elZ reads K b' _ _ _ _ _ _
    tk (testMem _ sc₀ ab) (testMem _ sc₁ cb) insZ ent' rx' lowZ
  exact ⟨G,dG,f,K,b',_,eK,eb,insZ,lowZ,cutF,viewCut (zf h) step.target zr ZY cutF,gvF,real⟩

theorem extendWithHistory_conditional (prepare : OddBase.Expected.prepare.{u})
    (build : OddCollapse.Expected.build.{u}) (identify : OddLower.Expected.identify.{u}) :
    Expected.extendWithHistory.{u} :=
  ⟨padDiagram,positive_conditional prepare build identify⟩

end PC2D1.FND06.OddRound

universe v8_closure_a16bff981f300acf_u0
theorem _root_.«PC2D1».«FND06».«OddRound».«extendWithHistory» : _root_.«PC2D1».«FND06».«OddRound».«Expected».«extendWithHistory».{v8_closure_a16bff981f300acf_u0} :=
  @_root_.«PC2D1».«FND06».«OddRound».«extendWithHistory_conditional».{v8_closure_a16bff981f300acf_u0} (@_root_.«PC2D1».«FND06».«OddBase».«prepare».{v8_closure_a16bff981f300acf_u0}) (@_root_.«PC2D1».«FND06».«OddCollapse».«build».{v8_closure_a16bff981f300acf_u0}) (@_root_.«PC2D1».«FND06».«OddLower».«identify».{v8_closure_a16bff981f300acf_u0})
theorem _root_.«PC2D1».«FND06».«OddRound».«insertion» : _root_.«PC2D1».«FND06».«OddRound».«insertionExpected».{v8_closure_a16bff981f300acf_u0} :=
  @_root_.«PC2D1».«FND06».«OddRound».«insertion_conditional».{v8_closure_a16bff981f300acf_u0}
theorem _root_.«PC2D1».«FND06».«OddRound».«positive» : _root_.«PC2D1».«FND06».«OddRound».«positiveExpected».{v8_closure_a16bff981f300acf_u0} :=
  @_root_.«PC2D1».«FND06».«OddRound».«positive_conditional».{v8_closure_a16bff981f300acf_u0} (@_root_.«PC2D1».«FND06».«OddBase».«prepare».{v8_closure_a16bff981f300acf_u0}) (@_root_.«PC2D1».«FND06».«OddCollapse».«build».{v8_closure_a16bff981f300acf_u0}) (@_root_.«PC2D1».«FND06».«OddLower».«identify».{v8_closure_a16bff981f300acf_u0})
theorem _root_.«PC2D1».«FND06».«OddRound».«root» : _root_.«PC2D1».«FND06».«OddRound».«rootExpected».{v8_closure_a16bff981f300acf_u0} :=
  @_root_.«PC2D1».«FND06».«OddRound».«root_conditional».{v8_closure_a16bff981f300acf_u0}
theorem _root_.«PC2D1».«FND06».«OddRound».«supply» : _root_.«PC2D1».«FND06».«OddRound».«supplyExpected».{v8_closure_a16bff981f300acf_u0} :=
  @_root_.«PC2D1».«FND06».«OddRound».«supply_conditional».{v8_closure_a16bff981f300acf_u0}
