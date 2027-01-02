import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddRound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddComparison
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddDefinability
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddImages
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddLegality
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalFixation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalLiftTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOneStep
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddComparison
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddDefinability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddImages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddLegality
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.InternalOddRound
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration D01_09c2
universe u
def Interface.Prefix_conditional : Expected.PrefixType.{u} := Expected.PrefixValue.{u}

variable {M : Type u} [Nonempty M] {W : World M} {P : Data M} {A : M}

open private HierarchyProof.stage HierarchyProof.stageReal HierarchyProof.stageTotal
  HierarchyProof.finishHierarchy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

theorem constantGraph (F : modelsZF W.r) (a y : M) :
    ∃ f, graphOn W.r f a ∧ ∀ i z, graphValue W.r f i z ↔ W.r i a ∧ z = y := by
  have d : D W.r (fun s : Bool → M => s false = y) :=
    ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl false,.inr y],fun _ => Iff.rfl⟩
  obtain ⟨_,φ,v,h⟩ := D.binary (R := fun _ z => z = y) d
  obtain ⟨f,g,e⟩ := (exactGraph W.r F φ v a (by
    intro i _
    exact ⟨y,(h i y).mpr rfl,fun z q => (h i z).mp q⟩)).exists
  exact ⟨f,g,fun i z => (e i z).trans (and_congr_right fun _ => h i z)⟩

theorem rankBound (F : modelsZF W.r) (x : M) : ∃ v, InternalIteration.Bound W.r v ∧ W.r x v := by
  obtain ⟨_,r,hr⟩ := rankRecursion.{u}
  obtain ⟨q,hq⟩ := transfiniteRecursion.{u} HierarchyProof.stage
  have recu := (hq W.r F Fin.elim0 (HierarchyProof.stageTotal F Fin.elim0)).1
  have V := HierarchyProof.finishHierarchy F (hr W.r F Fin.elim0).2.2.1 recu
  obtain ⟨z,hz⟩ := (V.1.1 x).exists
  obtain ⟨a,ha,za⟩ := Uniform.largerDomain (W := W) F
    ((ordinalRealize W.r (fun _ => z) ()).2.1.mpr (V.1.2 _ _ hz).1)
  have oa := ord ha.1
  obtain ⟨d,od,ad,_⟩ := D01_09c5.nextOrd F ha.1
  obtain ⟨v,hv⟩ := (V.2.2.1 a oa).exists
  obtain ⟨_,g,hg,ag,_⟩ := recu.2 d (ord od)
  refine ⟨v,⟨a,d,g,oa,fun h => h z za,?_,ad,hg,(ag a ((ad a).mpr (.inr rfl)) v).mpr hv,?_⟩,
    ((V.2.2.2.1 _ _ hv).2.2.2.2.2 x z hz).mpr za⟩
  · intro i hi
    obtain ⟨j,ij,ja⟩ := ha.2.2 i hi
    exact ⟨j,ja,ij⟩
  intro i y iy t
  have id' := (hg.1.1 i).mpr ⟨y,iy⟩
  obtain ⟨uniq,f,hf,af,b,hb,step⟩ := recu.2 i (ordMember (ord od) id')
  obtain rfl := uniq.unique hb ((ag i id' y).mp iy)
  rw [(HierarchyProof.stageReal _ _ _ _).mp step]
  constructor
  · rintro ⟨j,w,jw,sub⟩
    have ji := (hf.1.1 j).mpr ⟨w,jw⟩
    exact ⟨j,w,ji,(ag j ((ord od).1 _ id' _ ji) w).mpr ((af j ji w).mp jw),sub⟩
  · rintro ⟨j,w,ji,jw,sub⟩
    exact ⟨j,w,(af j ji w).mpr ((ag j ((ord od).1 _ id' _ ji) w).mp jw),sub⟩

theorem atRoot (F : modelsZF W.r) (hz : W.r (W.num 0) P.ω) (c x : M) :
    ImageAt W P c (W.num 0) x x := by
  let z := W.num 0
  have zero : Zero W.r z := W.zero
  have one (i) : W.r i (W.num 1) ↔ i = z :=
    (W.succ 0 i).trans (or_iff_right (W.zero i))
  have node : Node W.r P.ω c z := ⟨hz,.inl zero⟩
  have anc : Ancestor W.r P.ω c z z :=
    ⟨node,node,.inr rfl,fun _ h _ => h⟩
  have dom : InternalIteration.Domain W.r P.ω c z x := by
    obtain ⟨v,b,hv⟩ := rankBound F x
    obtain ⟨g,hg,e⟩ := constantGraph F (W.num 1) v
    have gv := (e z v).mpr ⟨(one z).mpr rfl,rfl⟩
    refine ⟨node,v,g,z,v,⟨b,⟨_,W.succ 0,hg⟩,(emptySeq (W := W) z).1,?_,
      fun i hi => (zero i hi).elim⟩,gv,hv⟩
    intro i hi
    exact (e i v).mpr ⟨(one i).mpr (setExt F fun t => iff_of_false (hi t) (zero t)),rfl⟩
  obtain ⟨g,hg,e⟩ := constantGraph F (W.num 1) x
  have gx := (e z x).mpr ⟨(one z).mpr rfl,rfl⟩
  refine ⟨anc,W.num 1,g,?_,hg,gx,gx,?_,?_⟩
  · intro i
    rw [one]
    constructor
    · rintro rfl
      exact ⟨anc,anc⟩
    · rintro ⟨_,_,_,(h|h),_⟩
      · exact (zero i h).elim
      · exact h
  · intro i y h
    obtain ⟨hi,rfl⟩ := (e i y).mp h
    obtain rfl := (one i).mp hi
    exact dom
  · rintro b n y w ⟨i,ni,_⟩ _ hw
    have nz := (one n).mp ((e n w).mp hw).1
    exact (zero i (nz ▸ (ni i).mpr (.inr rfl))).elim

theorem emptyPrefix {H : {C // Hierarchy W C}} {T L L₁ R Γ : M}
    (h : assumptions W P A) (hc : construction W P H T L L₁ R Γ) :
    let z := W.num 0
    Prefix W P T L R Γ z z z z z z := by
  have F := zf h
  obtain ⟨z,hz,ez⟩ := (D01_09e1.omega h).1.1
  obtain rfl : z = W.num 0 := setExt F fun i => iff_of_false (ez i) (W.zero i)
  obtain ⟨_,_,_,hr,_⟩ := hc
  have g := (emptySeq (W := W) P.X).1
  refine ⟨hz,emptySeq _,?_,⟨hz,D01_09e1.omega h,g,fun i hi => (W.zero i hi).elim⟩,
    fun i _ _ _ _ hi => (W.zero i hi).elim,g,g,⟨R,atRoot F hz _ _,hr⟩,
    fun i hi => (W.zero i hi).elim⟩
  obtain ⟨f,hf,e⟩ := constantGraph F (W.num 1) (W.num 0)
  have fv := (e (W.num 0) (W.num 0)).mpr ⟨(W.succ 0 _).mpr (.inr rfl),rfl⟩
  exact ⟨_,f,W.succ 0,hf,fv,fv,fun i hi => (W.zero i hi).elim⟩

/-- Apply the lower test in the new odd model. The final premise is the
consequence of the transferred request tests. No injectivity of slot values
is used, only functionality at each specified index. -/
theorem realizeInsertion (Z : SetTheory.models W.r Core.ZFC)
    {H : M → Stage M} (hh : Hierarchy W H)
    {η δ h k l m p τ d κ b x L S f q : M}
    (hk : Internal.Succ W h k) (kl : Internal.Succ W k l)
    (zk : W.r (W.num 0) k) (ip : insertBeforeLast W k l m p)
    (old : Internal.Realizes W H η δ l x κ b)
    (low : Internal.Lower W l m p τ d κ b)
    (head : Internal.Get W x (W.num 0) S) (last : Internal.Get W x k L)
    (gf : graphOn W.r f h)
    (entries : ∀ i, W.r i h → ∃ j y, Internal.Succ W i j ∧ W.r j k ∧
      graphValue W.r f i y ∧ Internal.Get W x j (W.pair i y))
    (tests : ∀ ν z, Internal.Realizes W H ν δ m z τ d →
      ∃ a T g, Internal.Get W z l a ∧ PreExtender.IsOrdinal W.r a ∧ Internal.Succ W a ν ∧
        Internal.Get W z (W.num 0) T ∧ graphOn W.r g k ∧ node W.r T k q g ∧
        ∀ i, W.r i k → ∃ j y, Internal.Succ W i j ∧ W.r j l ∧
          graphValue W.r g i y ∧ Internal.Get W z j (W.pair i y)) :
    ∃ ν z g, W.r ν η ∧ Internal.Succ W L ν ∧ Internal.Realizes W H ν δ m z τ d ∧
      Internal.Get W z l L ∧ Internal.Get W z (W.num 0) S ∧
      graphOn W.r g k ∧ node W.r S k q g ∧ cut W.r g h f ∧
      (∃ y, graphValue W.r g h y ∧ Internal.Get W z k (W.pair h y)) ∧
      ∀ i, W.r i k → ∃ j y, Internal.Succ W i j ∧ W.r j l ∧
        graphValue W.r g i y ∧ Internal.Get W z j (W.pair i y) := by
  have F : modelsZF W.r := fun _ e => Z _ (.inr e)
  obtain ⟨ν,z,lt,rz,mt⟩ := lowerInternal W Z H hh η δ old.2.2.1.1 l m p τ d κ b x old low
  have move {i j y} (hi : W.r i l) (ij : Internal.Get W p i j) (iy : Internal.Get W x i y) :
      Internal.Get W z j y := by
    obtain ⟨j',y',ij',iy',out⟩ := mt i hi
    rwa [getUnique F ij ij',getUnique F iy iy']
  have same {i y} (hi : W.r i k) :=
    move (y := y) ((kl i).mpr (.inl hi)) (ip.2.1 i hi)
  obtain ⟨a,T,g,ga,_,sa,gt,gg,ng,slots⟩ := tests ν z rz
  obtain rfl := getUnique F ga (move ((kl k).mpr (.inr rfl)) ip.2.2 last)
  obtain rfl := getUnique F gt (same zk head)
  refine ⟨ν,z,g,lt,sa,rz,ga,gt,gg,ng,⟨gf,graphSub F gf ?_⟩,?_,slots⟩
  · intro i hi y iy
    obtain ⟨j,u,ij,jk,iu,ju⟩ := entries i hi
    obtain ⟨a,v,ia,_,iv,av⟩ := slots i ((hk i).mpr (.inl hi))
    obtain rfl := succEq F ij ia
    have uv := (W.pair_injective (getUnique F (same jk ju) av)).2
    rwa [vals gf iy iu,uv]
  · obtain ⟨j,y,hj,_,gy,gy'⟩ := slots h ((hk h).mpr (.inr rfl))
    obtain rfl := succEq F hk hj
    exact ⟨y,gy,gy'⟩


section Supplier
variable {H : {C // Hierarchy W C}} {T L L₁ R Γ i q j x l τ d : M}

/-- In the supplier, use the two successive cuts of q to recover the
response rule at any earlier coordinate. -/
theorem earlierResponse (h : assumptions W P A)
    (hc : construction W P H T L L₁ R Γ) (hi : W.r i P.ω)
    (qr : W.r q R) (gq : graphOn W.r q i) (ji : W.r j i)
    (entry : graphValue W.r q j (W.pair x (Internal.pack W l τ d))) :
    admissible W P l τ d ∧ Internal.Elastic W l d := by
  have F := zf h
  have fac := omegaOrder W.r F _ (D01_09e1.omega h)
  obtain ⟨a,_,ja,gap⟩ := (fac.2 j (fac.1 i hi j ji)).2.2.2.2
  obtain ⟨Y,hy⟩ := (existsRange W.r F q).exists
  have sq : Omega.finiteSeq W.r Y i q := ⟨gq,fun u v e => (hy v).mpr ⟨u,e⟩⟩
  obtain ⟨p,cp⟩ := getCut h hi sq ji
  obtain ⟨_,_,tree,_,_,rule⟩ := hc
  have pr := tree.2 q qr i gq j ji p cp
  have nxt : ∃ v, cut W.r q a v ∧ W.r v R := by
    rcases (gap i hi).mp ji with e|e
    · exact ⟨q,⟨e ▸ gq,fun _ => id⟩,qr⟩
    · obtain ⟨v,cv⟩ := getCut h hi sq e
      exact ⟨v,cv,tree.2 q qr i gq a e v cv⟩
  obtain ⟨v,cv,vr⟩ := nxt
  have restrict {b y} (ba : W.r b a) (by' : graphValue W.r q b y) : graphValue W.r v b y := by
    obtain ⟨z,hz⟩ := (cv.1.1.2 b ba).exists
    rwa [vals gq by' (gvSub cv.2 hz)]
  have vp : cut W.r v j p :=
    ⟨cp.1,graphSub F cp.1 fun b bj _ e => restrict ((ja b).mpr (.inl bj)) (gvSub cp.2 e)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,step⟩ := rule p j pr cp.1
  obtain ⟨_,_,_,eq,ans⟩ := (step a v x _ ja vp cv.1
    (restrict ((ja j).mpr (.inr rfl)) entry)).mp vr
  simp only [Internal.pack,pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨ans.1,ans.2.1⟩

/-- The ordinal b can be any upper bound for previous supports below δ. -/
theorem supplierChoice (h : assumptions W P A)
    (hc : construction W P H T L L₁ R Γ) (hi : W.r i P.ω) (nz : i ≠ W.num 0)
    (qr : W.r q R) (gq : graphOn W.r q i) (b : M) (bd : W.r b P.δ) :
    ∃ k s t l m κ y r j x τ d p,
      graphValue W.r T i t ∧ Omega.finiteSeq W.r P.ω k t ∧ inputAt W P q k s ∧
      graphValue W.r Γ q (Internal.pack W m κ y) ∧
      request W P H k s t l m κ y r ∧ transition W P H T Γ q i k s t l m κ y ∧
      W.r j i ∧ graphValue W.r q j (W.pair x (Internal.pack W l τ d)) ∧
      (∃ a v, Internal.Succ W a k ∧ cut W.r t a v ∧ graphValue W.r T j v) ∧
      insertBeforeLast W k l m p ∧ Internal.Exceeds W H P.δ l m p κ y τ d ∧
      admissible W P l τ d ∧ Internal.Elastic W l d ∧
      ∃ e : Over W, inV W e.E.graph P.δ ∧ e.B.κ = τ ∧ W.r b e.B.support ∧
        aboveOmega W κ e.B.support ∧ Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
        ∃ K B, Image W e τ K ∧ Image W e d B ∧ Internal.Lower W l m p κ y K B ∧
          ∃ lab, Internal.labels W l lab ∧ InternalOneStep.Changed.{u,u} W e τ d K B κ
            (InternalRecordTests.lowerCode W l m p κ y lab) := by
  obtain ⟨_,_,_,_,_,rule⟩ := id hc
  obtain ⟨k,s,t,l,m,κ,y,r,gt,ts,ss,pr,gu,req,_,_,tr,_⟩ := rule q i qr gq
  have tr' := tr nz
  obtain ⟨_,j,a,v,t',x,τ,d,p,ji,gj,ak,ct,_,entry,_,ins,exc⟩ := tr'
  have prior := earlierResponse h hc hi qr gq ji entry
  have ad := requestAdmissible (zf h) req
  obtain ⟨z,hz,_,e,ge,ce,be,ze,ie,se,K,B,ik,ib,_,lo,_,_,_,_,_,lab,hl,_,_,ch⟩ :=
    InternalOneStep.oneStep.{u,u} W (zfc h) H P.δ l m p κ y τ d prior.2 exc ad.2.2.2 b bd
  exact ⟨k,s,t,l,m,κ,y,r,j,x,τ,d,p,gt,ts,⟨ss,pr⟩,gu,req,tr nz,ji,entry,⟨a,t',ak,ct,gj⟩,
    ins,exc,prior.1,prior.2,e,ge,ce,be,⟨z,hz.1,hz.2.1,ze⟩,ie,se,K,B,ik,ib,lo,lab,hl,ch⟩
end Supplier

theorem boundedFixation {c a : M} (h : assumptions W P A)
    (fin : InternalIteration.Finite W.r P.ω c a) (bound : Bounds W P c a) :
    InternalFixation.Result W.r P.ω c a P.δ P.θ := by
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  exact InternalFixation.fixed W.r (zfc h) P.ω (D01_09e1.omega h) c a fin
    P.δ P.θ h.1 (ord bd.2.2.1) bd.2.2.2.1 bound

/-- Identify the first intervening strength from the recorded reply.
The mark is independent of the rest of the intervening extenders. -/
theorem markFromHistory {T L R Γ n s c a q G j x m τ d : M}
    (h : assumptions W P A) (pref : Prefix W P T L R Γ n s c a q G)
    (jn : W.r j n) (entry : graphValue W.r q j (W.pair x (Internal.pack W m τ d))) :
    ∃ i b, Twice W j i ∧ Next W.r i b ∧
      ∀ c', InternalEvaluation.Same W.r c c' a → Mark W.r c' a b τ := by
  obtain ⟨i,b,e,_,_,_,_,_,w,m',τ',d',_,κ,ρ,f,tw,ib,_,_,_,_,wq,ew,_,_,_,_,_,
    ⟨u,⟨v,y,z,gv,p₁,p₂,p₃⟩,_⟩,⟨l,hl,tl,lr⟩,_⟩ := pref.2.2.2.2.2.2.2.2 j jn
  have eq := (W.pair_injective (vals pref.2.2.2.2.2.1 entry wq)).2.trans ew
  have et := (W.pair_injective eq).1
  refine ⟨i,b,tw,ib,?_⟩
  intro c' same ba
  have fac := omegaOrder W.r (zf h) _ (D01_09e1.omega h)
  have ob := (fac.2 b (fac.1 _ pref.2.2.2.1.1 b ba)).1
  have tr := (ordMember h.1.1.1 (pref.2.2.2.2.1 b u κ ρ f ba ⟨v,y,z,gv,p₁,p₂,p₃⟩).2).1 _ lr _ tl
  refine ⟨b,u,κ,ρ,f,.inr rfl,ba,⟨v,y,z,(same b ba v).mp gv,p₁,p₂,p₃⟩,et.symm ▸ tr,?_⟩
  intro r rb br
  rcases rb with rb|rfl
  · exact (irreflSet (zf h) b (ob _ br _ rb)).elim
  · exact (irreflSet (zf h) _ br).elim


section Stability
open InternalEvaluation
variable {c d h o i j : M}

omit [Nonempty M] in
theorem sameActive (s : Same W.r c d h) (ih : W.r i h) (b k r g : M) :
    Active W.r c i b k r g ↔ Active W.r d i b k r g := by
  simp only [Active,s i ih]

omit [Nonempty M] in
theorem samePad (s : Same W.r c d h) (ih : W.r i h) :
    Pad W.r c i ↔ Pad W.r d i := by
  simp only [Pad,s i ih]

theorem stableOfSame (F : modelsZF W.r) (om : Omega.leastInductive W.r o)
    (ho : W.r h o) (s : Same W.r c d h) : Stable W.r o c d h := by
  have facts := omegaOrder W.r F _ om
  have down {a b} (ab : Le W.r a b) (bh : Le W.r b h) : Le W.r a h := by
    rcases bh with bh|rfl
    · rcases ab with ab|rfl
      · exact .inl ((facts.2 h ho).1 _ bh _ ab)
      · exact .inl bh
    exact ab
  have lt {a b} (ab : W.r a b) (bh : Le W.r b h) : W.r a h := by
    rcases bh with bh|rfl
    · exact (facts.2 h ho).1 _ bh _ ab
    exact ab
  have nd (a) (ah : Le W.r a h) : Node W.r o c a ↔ Node W.r o d a := by
    unfold Node
    refine and_congr_right fun _ => or_congr_right ?_
    apply exists_congr
    intro i
    apply exists_congr
    intro x
    exact and_congr_right fun ia => s i (lt ((ia i).mpr (.inr rfl)) ah) x
  have link (a b) (bh : Le W.r b h) : Link W.r c a b ↔ Link W.r d a b := by
    apply exists_congr
    intro i
    apply and_congr_right
    intro ib
    have ih := lt ((ib i).mpr (.inr rfl)) bh
    simp only [Parent,samePad s ih,sameActive s ih]
  have anc (a b) (bh : Le W.r b h) :
      Ancestor W.r o c a b ↔ Ancestor W.r o d a b := by
    by_cases ab : Le W.r a b
    · simp only [Ancestor,nd a (down ab bh),nd b bh]
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      apply forall_congr'; intro B
      apply imp_congr_right; intro _
      apply imp_congr_left
      apply forall_congr'; intro i
      apply forall_congr'; intro j
      apply imp_congr_right; intro _
      apply imp_congr_right; intro jb
      rw [link i j (down jb bh)]
    simp [Ancestor,ab]
  have calcs (a) (ah : Le W.r a h) (v D U) :
      Calculation W.r c a v D U ↔ Calculation W.r d a v D U := by
    unfold Calculation
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply forall_congr'; intro i
    apply imp_congr_right; intro ia
    simp only [InternalIteration.Step,samePad s (lt ia ah),sameActive s (lt ia ah)]
  have dom (a) (ah : Le W.r a h) (x) :
      InternalIteration.Domain W.r o c a x ↔ InternalIteration.Domain W.r o d a x := by
    simp only [InternalIteration.Domain,nd a ah,calcs a ah]
  have names (a) (ah : W.r a h) (f k x) :
      QuotientName W.r o c a f k x ↔ QuotientName W.r o d a f k x := by
    apply exists_congr; intro b
    obtain ⟨b',_,ab',gap⟩ := (facts.2 a (facts.1 h ho a ah)).2.2.2.2
    by_cases ab : Internal.Succ W a b
    · obtain rfl := succEq F ab ab'
      have bh : Le W.r b h := ((gap h ho).mp ah).symm
      simp only [nd b bh,calcs b bh]
    simp only [show ¬ Next W.r a b from ab, false_and,exists_false]
  have edge (a b) (bh : Le W.r b h) (x y) :
      Edge W.r o c a b x y ↔ Edge W.r o d a b x y := by
    apply exists_congr; intro i
    apply and_congr_right; intro ib
    have ih := lt ((ib i).mpr (.inr rfl)) bh
    simp only [samePad s ih,sameActive s ih,names i ih]
  refine ⟨?_,names⟩
  intro b bh
  refine ⟨dom b bh,calcs b bh,?_⟩
  intro a _
  refine ⟨anc a b bh,?_⟩
  have forward (t u : M)
      (A : ∀ i j, Le W.r j h → (Ancestor W.r o t i j ↔ Ancestor W.r o u i j))
      (D : ∀ i, Le W.r i h → ∀ x, InternalIteration.Domain W.r o t i x ↔ InternalIteration.Domain W.r o u i x)
      (L : ∀ i j, Le W.r j h → (Link W.r t i j ↔ Link W.r u i j))
      (E : ∀ i j, Le W.r j h → ∀ x y, Edge W.r o t i j x y ↔ Edge W.r o u i j x y)
      (x y) : Map W.r o t a b x y → Map W.r o u a b x y := by
    rintro ⟨ab,B,g,key,gg,gx,gy,dg,eg⟩
    have small {i z} (gi : graphValue W.r g i z) :=
      down ((key i).mp ((gg.1.1 i).mpr ⟨z,gi⟩)).2.2.2.1 bh
    refine ⟨(A a b bh).mp ab,B,g,?_,gg,gx,gy,fun i z gi => (D i (small gi) z).mp (dg i z gi),?_⟩
    · intro i
      rw [key,A i b bh]
      exact and_congr_left fun ib => A a i (down ib.2.2.1 bh)
    · intro i j z w lij gi gj
      exact (E i j (small gj) z w).mp (eg i j z w ((L i j (small gj)).mpr lij) gi gj)
  exact fun x y => ⟨forward c d anc dom link edge x y,forward d c
    (fun i j e => (anc i j e).symm) (fun i e z => (dom i e z).symm)
    (fun i j e => (link i j e).symm) (fun i j e z w => (edge i j e z w).symm) x y⟩

end Stability

namespace Duplicate
open InternalEvaluation
variable {c i j : M}

def Code (W : World M) (c : M) := graphOn W.r c (W.num 1) ∧
  graphValue W.r c (W.num 0) (W.num 0)

omit [Nonempty M] in
theorem oneMem (W : World M) (x) : W.r x (W.num 1) ↔ x = W.num 0 :=
  (W.succ 0 x).trans (or_iff_right (W.zero x))

omit [Nonempty M] in
theorem bit (W : World M) (x) :
    Le W.r x (W.num 1) ↔ x = W.num 0 ∨ x = W.num 1 :=
  or_congr (oneMem W x) Iff.rfl

omit [Nonempty M] in
theorem pad (cc : Code W c) : Pad W.r c (W.num 0) := ⟨_,cc.2,W.zero⟩

theorem inactive (F : modelsZF W.r) (cc : Code W c) (i b k r g) :
    ¬ Active W.r c i b k r g := by
  rintro ⟨x,y,_,gv,px,_⟩
  obtain rfl := (oneMem W i).mp ((cc.1.1.1 i).mpr ⟨x,gv⟩)
  exact pair_ne_zero W b y (((pairExists W.r F b y).unique (W.pairs _ _) px).trans
    (vals cc.1 gv cc.2))

theorem link (F : modelsZF W.r) (cc : Code W c) :
    Link W.r c i j ↔ i = W.num 0 ∧ j = W.num 1 := by
  constructor
  · rintro ⟨a,aj,(⟨⟨z,gz,_⟩,rfl⟩|⟨k,r,g,act⟩)⟩
    · obtain rfl := (oneMem W i).mp ((cc.1.1.1 i).mpr ⟨z,gz⟩)
      exact ⟨rfl,succEq F aj (W.succ 0)⟩
    exact (inactive F cc _ _ _ _ _ act).elim
  rintro ⟨rfl,rfl⟩
  exact ⟨_,W.succ 0,.inl ⟨pad cc,rfl⟩⟩

theorem zeroOmega (h : assumptions W P A) : W.r (W.num 0) P.ω := by
  obtain ⟨z,hz,ez⟩ := (D01_09e1.omega h).1.1
  rwa [← show z = W.num 0 from setExt (zf h) fun i => iff_of_false (ez i) (W.zero i)]

theorem oneOmega (h : assumptions W P A) : W.r (W.num 1) P.ω :=
  succNat h (zeroOmega h) (W.succ 0)

theorem isNode (h : assumptions W P A) (cc : Code W c) (hi : Le W.r i (W.num 1)) :
    Node W.r P.ω c i := by
  rcases (bit W _).mp hi with rfl|rfl
  · exact ⟨zeroOmega h,.inl W.zero⟩
  exact ⟨oneOmega h,.inr ⟨_,_,W.succ 0,cc.2⟩⟩

omit [Nonempty M] in
theorem below {x} (xi : Le W.r x i) (hi : Le W.r i (W.num 1)) :
    Le W.r x (W.num 1) := by
  rcases (bit W _).mp hi with rfl|rfl
  · rcases xi with h|rfl
    · exact (W.zero _ h).elim
    exact .inl ((oneMem W _).mpr rfl)
  exact xi

theorem anc (h : assumptions W P A) (cc : Code W c) (hj : Le W.r j (W.num 1))
    (ij : Le W.r i j) : Ancestor W.r P.ω c i j := by
  refine ⟨isNode h cc (below ij hj),isNode h cc hj,ij,?_⟩
  intro B jb closed
  rcases ij with ij|rfl
  · rcases (bit W _).mp hj with rfl|rfl
    · exact (W.zero _ ij).elim
    exact closed _ _ jb (.inr rfl) ((link (zf h) cc).mpr ⟨(oneMem W _).mp ij,rfl⟩)
  exact jb

theorem full (h : assumptions W P A) (cc : Code W c) (hi : Le W.r i (W.num 1)) (x) :
    InternalIteration.Domain W.r P.ω c i x := by
  have F := zf h
  obtain ⟨v,b,xv⟩ := rankBound F x
  rcases (bit W _).mp hi with rfl|rfl
  · obtain ⟨_,_,_,_,_,gx,_,dg,_⟩ := atRoot F (zeroOmega h) c x
    exact dg _ _ gx
  obtain ⟨D,gD,val⟩ := constantGraph F (W.num 2) v
  have dv := (val (W.num 1) v).mpr ⟨numMem W (by decide : 1 < 2),rfl⟩
  refine ⟨isNode h cc (.inr rfl),v,D,c,v,⟨b,⟨_,W.succ 1,gD⟩,cc.1,?_,?_⟩,dv,xv⟩
  · intro z ez
    obtain rfl := setExt F fun t => iff_of_false (ez t) (W.zero t)
    exact (val _ _).mpr ⟨numMem W (by decide : 0 < 2),rfl⟩
  · intro a ha
    obtain rfl := (oneMem W _).mp ha
    exact ⟨_,_,_,W.succ 0,dv,cc.2,.inl ⟨pad cc,
      (val _ _).mpr ⟨numMem W (by decide : 0 < 2),rfl⟩,W.zero⟩⟩

theorem noName (F : modelsZF W.r) (cc : Code W c) {o f a x} :
    ¬ QuotientName W.r o c i f a x := by
  rintro ⟨j,v,D,U,C,ij,_,calcs,uc,z,_,w,hw,_⟩
  obtain ⟨_,_,C',_,_,uc',step⟩ := calcs.2.2.2.2 i ((ij i).mpr (.inr rfl))
  obtain rfl := vals calcs.2.2.1 uc uc'
  rcases step with ⟨_,_,empty⟩|⟨_,_,_,_,_,active,_⟩
  · exact empty w hw
  exact inactive F cc _ _ _ _ _ active

theorem mapIff (h : assumptions W P A) (cc : Code W c) (hj : Le W.r j (W.num 1)) (x y) :
    Map W.r P.ω c i j x y ↔ Le W.r i j ∧ x = y := by
  have F := zf h
  constructor
  · rintro ⟨a,_,_,_,gg,gx,gy,_,edges⟩
    refine ⟨a.2.2.1,?_⟩
    rcases a.2.2.1 with ij|rfl
    · rcases (bit W _).mp hj with rfl|rfl
      · exact (W.zero _ ij).elim
      obtain ⟨_,_,(⟨_,_,e⟩|⟨_,_,_,_,act,_⟩)⟩ :=
        edges i _ _ _ ((link F cc).mpr ⟨(oneMem W _).mp ij,rfl⟩) gx gy
      · exact e
      exact (inactive F cc _ _ _ _ _ act).elim
    exact vals gg gx gy
  rintro ⟨ij,rfl⟩
  have a := anc h cc hj ij
  obtain ⟨B,hB⟩ := TypeArchive.cutSet F (W.num 2)
    (P := fun n => Le W.r i n ∧ Le W.r n j)
    (by
      unfold Le
      have di : D W.r (fun s : Unit → M => W.r i (s ())) :=
        (D.mem W.r true false).sub (fun b => if b then .inr i else .inl ())
      exact (dor di ((teq () (tconst i)).cong fun _ => eq_comm)).and
        (dor (dparam () j) (teq () (tconst j))))
  have key (n) : W.r n B ↔ Ancestor W.r P.ω c i n ∧ Ancestor W.r P.ω c n j := by
    rw [hB]
    constructor
    · exact fun ⟨_,u,v⟩ => ⟨anc h cc (below v hj) u,anc h cc hj v⟩
    rintro ⟨u,v⟩
    exact ⟨(W.succ 1 n).mpr (below v.2.2.1 hj),u.2.2.1,v.2.2.1⟩
  obtain ⟨g,gg,eg⟩ := constantGraph F B x
  refine ⟨a,B,g,key,gg,(eg _ _).mpr ⟨(key _).mpr ⟨anc h cc (below ij hj) (.inr rfl),a⟩,rfl⟩,
    (eg _ _).mpr ⟨(key _).mpr ⟨a,anc h cc hj (.inr rfl)⟩,rfl⟩,?_,?_⟩
  · intro n z gn
    exact full h cc (below ((key n).mp ((eg _ _).mp gn).1).2.2.2.1 hj) z
  · intro b n z w l gz gw
    obtain ⟨rfl,rfl⟩ := (link F cc).mp l
    exact ⟨_,W.succ 0,.inl ⟨pad cc,rfl,((eg _ _).mp gz).2.trans ((eg _ _).mp gw).2.symm⟩⟩

def Read (W : World M) (z y : M) :=
  (∃ i, Le W.r i (W.num 1) ∧ z = W.pair (W.num 0) (W.pair i y)) ∨
  ∃ i j, Le W.r j (W.num 1) ∧ Le W.r i j ∧
    z = W.pair (W.num 2) (W.pair i (W.pair j y))

omit [Nonempty M] in
theorem readUnique {z y y' : M} (r : Read W z y) (s : Read W z y') : y = y' := by
  rcases r with ⟨i,_,rfl⟩|⟨i,j,_,_,rfl⟩ <;>
    rcases s with ⟨a,_,e⟩|⟨a,b,_,_,e⟩ <;> simp [pairEq,numEq] at e
  · exact e.2
  · exact e.2.2

theorem readDef (F : modelsZF W.r) : Def₂ W.r (Read W) := by
  intro α i j
  unfold Read Le
  repeat' first
    | apply dor | apply D.ex | apply D.and | refine D.mem _ _ _
    | refine dparam _ _ | refine deq _ _ _ | apply teq | apply tpair F
    | apply tvar | apply tconst

theorem query (h : assumptions W P A) (cc : Code W c) (z y) :
    Query W.r P.ω c (W.num 1) z y ↔ Read W z y := by
  have F := zf h
  have eq {a b x} (q : kuratowski W.r a b x) := (pairExists W.r F a b).unique q (W.pairs _ _)
  constructor
  · rintro ⟨a,b,d,u,za,ab,bd,t⟩
    obtain rfl := setExt F fun i => iff_of_false (za i) (W.zero i)
    obtain rfl := succEq F ab (W.succ 0)
    obtain rfl := succEq F bd (W.succ 1)
    rcases t with ⟨e,i,hi,p,_⟩|⟨_,_,_,_,_,_,_,_,qn⟩|⟨e,i,j,x,v,hj,p,r,m⟩
    · exact .inl ⟨i,hi,by rw [eq e,eq p]⟩
    · exact (noName F cc qn).elim
    obtain ⟨ij,rfl⟩ := (mapIff h cc hj _ _).mp m
    exact .inr ⟨i,j,hj,ij,by rw [eq e,eq p,eq r]⟩
  rintro (⟨i,hi,rfl⟩|⟨i,j,hj,ij,rfl⟩)
  · exact ⟨_,_,_,_,W.zero,W.succ 0,W.succ 1,
      .inl ⟨W.pairs _ _,i,hi,W.pairs _ _,full h cc hi y⟩⟩
  exact ⟨_,_,_,_,W.zero,W.succ 0,W.succ 1,
    .inr (.inr ⟨W.pairs _ _,i,j,y,_,hj,W.pairs _ _,W.pairs _ _,(mapIff h cc hj _ _).mpr ⟨ij,rfl⟩⟩)⟩

theorem table (h : assumptions W P A) (cc : Code W c) :
    InternalEvaluation.Table W.r P.ω c (W.num 1) := by
  intro B
  have F := zf h
  obtain ⟨d,hd⟩ := TypeArchive.cutSet F B (P := fun z => ∃ y, Read W z y)
    (D.ex (readDef F (some ()) none))
  obtain ⟨_,p,v,e⟩ := D.binary (R := Read W) (readDef F true false)
  obtain ⟨g,gg,eg⟩ := (exactGraph W.r F p v d (by
    intro z hz
    obtain ⟨y,hy⟩ := ((hd z).mp hz).2
    exact ⟨y,(e _ _).mpr hy,fun y' hy' => readUnique ((e _ _).mp hy') hy⟩)).exists
  refine ⟨d,g,gg,fun z y => ?_⟩
  rw [eg,hd,e,query h cc]
  exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,y,p.2⟩,p.2⟩⟩

end Duplicate

namespace Copy
open PreExtender
variable {N : Type u} [Nonempty N] (W : World M) (e : M ≃ N)

omit [Nonempty M] [Nonempty N] in
def world : World N where
  r x y := W.r (e.symm x) (e.symm y)
  pair x y := e (W.pair (e.symm x) (e.symm y))
  num i := e (W.num i)
  pairs x y := by
    have two {a b t} (h : twoSet W.r a b t) :
        twoSet (fun x y => W.r (e.symm x) (e.symm y)) (e a) (e b) (e t) := by
      intro z
      simp only [e.symm_apply_apply,h _,Equiv.symm_apply_eq]
    obtain ⟨s,hs,t,ht,p⟩ := W.pairs (e.symm x) (e.symm y)
    refine ⟨e s,?_,e t,?_,two p⟩
    · simpa using two hs
    · simpa using two ht
  zero x := by simp only [e.symm_apply_apply]; exact W.zero _
  succ i x := by simp only [e.symm_apply_apply,W.succ,Equiv.symm_apply_eq]

omit [Nonempty M] [Nonempty N] in
theorem mem (a b : M) : (world W e).r (e a) (e b) ↔ W.r a b := by
  simp [world]

theorem formula {α : Type} (p : Form α) (s : α → M) :
    Core.satisfies (world W e).r p (e ∘ s) ↔ Core.satisfies W.r p s := by
  let _ := Core.interpret W.r
  let _ := Core.interpret (world W e).r
  let j : FirstOrder.Language.Equiv L M N :=
    { toEquiv := e
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => mem W e _ _ }
  exact FirstOrder.Language.StrongHomClass.realize_formula j p

variable {W} (Z : SetTheory.models W.r Core.ZFC)
include Z
theorem zfcCopy : SetTheory.models (world W e).r Core.ZFC := by
  intro p hp
  rw [show (default : Empty → N) = e ∘ (default : Empty → M) from Subsingleton.elim _ _]
  exact (formula W e p default).mpr (Z p hp)

theorem inclusion : TypeArchive.Inclusion W (world W e) e.toEmbedding := by
  refine ⟨fun _ hp => Z _ (.inr hp),fun _ hp => zfcCopy e Z _ (.inr hp),?_⟩
  intro x z
  obtain ⟨a,rfl⟩ := e.surjective z
  change (world W e).r (e a) (e x) ↔ ∃ y, W.r y x ∧ e y = e a
  simp only [mem,EmbeddingLike.apply_eq_iff_eq,exists_eq_right]

theorem transfer {α : Type} {R : Uniform.Family.{u} α} (d : Uniform.U R) (s : α → M) :
    R (world W e) (e ∘ s) ↔ R W s := by
  obtain ⟨p,hp⟩ := d
  exact (hp _ (zfcCopy e Z) _).symm.trans ((formula W e p s).trans (hp _ Z s))


omit Z in
theorem historyGraph (F : modelsZF W.r) {H : {B // Hierarchy W B}} (hd : Defined W H)
    {η} (o : IsOrdinal W.r η) :
    ∃ g, graphOn W.r g η ∧ ∀ ν, W.r ν η →
      graphValue W.r g ν (W.pair (H.val ν).lower (H.val ν).elastic) := by
  obtain ⟨φ,hφ⟩ := hd
  let R (ν y) := ∃ l d, Core.satisfies W.r φ ![ν,l,d] ∧ y = W.pair l d
  have dr : Def₂ W.r R := by
    intro α i j
    unfold R
    apply D.ex
    apply D.ex
    apply D.and
    · exact ⟨_,inferInstance,φ,![.inl (some (some i)),.inl (some none),.inl none],fun _ => by
        apply iff_of_eq; congr 1; funext r; fin_cases r <;> rfl⟩
    exact dpair F (some none) none (some (some j))
  obtain ⟨_,p,v,hp⟩ := D.binary (R := R) (dr true false)
  have eq (ν y) (lt : W.r ν η) : instanceRel W.r p v ν y ↔
      y = W.pair (H.val ν).lower (H.val ν).elastic := by
    have vo := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (D01_09e1.ord o) lt)
    rw [hp]
    constructor
    · rintro ⟨l,d,hd,rfl⟩
      obtain ⟨rfl,rfl⟩ := (hφ _ vo _ _).mp hd
      rfl
    exact fun hy => ⟨_,_,(hφ _ vo _ _).mpr ⟨rfl,rfl⟩,hy⟩
  obtain ⟨g,gg,eg⟩ := (exactGraph W.r F p v η (by
    intro ν lt
    exact ⟨_,(eq _ _ lt).mpr rfl,fun y => (eq _ _ lt).mp⟩)).exists
  exact ⟨g,gg,fun ν lt => (eg _ _).mpr ⟨lt,(eq _ _ lt).mpr rfl⟩⟩

omit Z [Nonempty M] [Nonempty N] in
def stages (H : M → Stage M) (η : N) : Stage N :=
  ⟨e (H (e.symm η)).lower,e (H (e.symm η)).elastic⟩

omit Z [Nonempty M] [Nonempty N] in
theorem pair (W : World M) (a b) :
    (world W e).pair (e a) (e b) = e (W.pair a b) := by simp [world]

theorem real {H : M → Stage M} {η δ n x κ b}
    (r : Internal.Realizes W H η δ n x κ b) :
    Internal.Realizes (world W e) (stages e H) (e η) (e δ) (e n) (e x) (e κ) (e b) := by
  have t := transfer e Z (Uniform.uReal.{u} (0 : Fin 8) 1 2 3 4 5 6 7)
    ![(H η).lower,(H η).elastic,η,δ,n,x,κ,b]
  have he : stages e H (e η) = ⟨e (H η).lower,e (H η).elastic⟩ := by simp [stages]
  exact (Uniform.real_iff he).mp (t.mpr ((Uniform.real_iff
    (A := H) (η := η) (L := (H η).lower) (D := (H η).elastic) rfl).mpr r))


omit Z [Nonempty M] [Nonempty N] in
theorem rowL (W : World M) (η g i j p c δ x) :
    Uniform.RowL W η g (W.pair i (W.pair j (W.pair p (W.pair c (W.pair δ x))))) ↔
      Uniform.LowerAt W η g i j p c δ x := by
  constructor
  · rintro ⟨_,_,_,_,_,_,eq,t⟩
    simp only [pairEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
    exact t
  exact fun t => ⟨_,_,_,_,_,_,rfl,t⟩

omit Z [Nonempty M] [Nonempty N] in
theorem rowD (W : World M) (η g i δ κ x) :
    Uniform.RowD W η g (W.pair i (W.pair δ (W.pair κ x))) ↔ Uniform.ElasticAt W η g i δ κ x := by
  constructor
  · rintro ⟨_,_,_,_,eq,t⟩
    simp only [pairEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact t
  exact fun t => ⟨_,_,_,_,rfl,t⟩

set_option maxHeartbeats 1000000 in
theorem hierarchy {H : {B // Hierarchy W B}} (dh : Defined W H) :
    Hierarchy (world W e) (stages e H.val) := by
  intro η o
  obtain ⟨η,rfl⟩ := e.surjective η
  have J := inclusion e Z
  have ho := (InternalRecordTests.ordinal J η).mpr o
  obtain ⟨g,hg,ag⟩ := historyGraph J.ground dh ho
  have ge : graphOn (world W e).r (e g) (e η) := J.graph hg
  have ae : ∀ ν, (world W e).r ν (e η) → graphValue (world W e).r (e g) ν
      ((world W e).pair (stages e H.val ν).lower (stages e H.val ν).elastic) := by
    intro ν lt
    obtain ⟨ν,rfl⟩ := e.surjective ν
    simp only [stages,e.symm_apply_apply,pair]
    exact (J.gv _ _ _).mpr (ag ν ((mem W e _ _).mp lt))
  have hs := H.property η ho
  constructor
  · intro i j p c δ x
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨p,rfl⟩ := e.surjective p
    obtain ⟨c,rfl⟩ := e.surjective c
    obtain ⟨δ,rfl⟩ := e.surjective δ
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [← Uniform.lowerAt_iff ge ae,← rowL]
    simp only [Internal.L,stages,e.symm_apply_apply,pair,mem]
    refine ((hs.1 i j p c δ x).trans (Uniform.lowerAt_iff hg ag _ _ _ _ _ _).symm).trans ?_
    rw [← rowL]
    exact (transfer e Z (Uniform.uRowL Uniform.movesDef (0 : Fin 3) 1 2)
      ![η,g,W.pair i (W.pair j (W.pair p (W.pair c (W.pair δ x))))]).symm
  · intro i δ κ x
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨δ,rfl⟩ := e.surjective δ
    obtain ⟨κ,rfl⟩ := e.surjective κ
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [← Uniform.elasticAt_iff ge ae,← rowD]
    simp only [Internal.D,stages,e.symm_apply_apply,pair,mem]
    refine ((hs.2 i δ κ x).trans (Uniform.elasticAt_iff hg ag _ _ _ _).symm).trans ?_
    rw [← rowD]
    exact (transfer e Z (Uniform.uRowD Uniform.movesDef (0 : Fin 3) 1 2)
      ![η,g,W.pair i (W.pair δ (W.pair κ x))]).symm

theorem defined {H : {B // Hierarchy W B}} (dh : Defined W H) :
    Defined (world W e) ⟨stages e H.val,hierarchy e Z dh⟩ := by
  obtain ⟨φ,hφ⟩ := dh
  refine ⟨φ,?_⟩
  intro η o l d
  obtain ⟨η,rfl⟩ := e.surjective η
  obtain ⟨l,rfl⟩ := e.surjective l
  obtain ⟨d,rfl⟩ := e.surjective d
  have ho := (InternalRecordTests.ordinal (inclusion e Z) η).mpr o
  rw [show ![e η,e l,e d] = e ∘ ![η,l,d] by funext i; fin_cases i <;> rfl,formula,hφ η ho]
  simp [stages]

end Copy

namespace Duplicate
variable {c a L L₁ Γ κ b r : M} {H : {C // Hierarchy W C}}

omit [Nonempty M] in
def equivFull (d : ∀ x, InternalIteration.Domain W.r P.ω c a x) : M ≃ Carrier W P c a where
  toFun x := ⟨x,d x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem rootAsked (h : assumptions W P A) (dh : Defined W H)
    (gv : graphValue W.r Γ (W.num 0) (Internal.pack W (W.num 2) κ b))
    (req : request W P H (W.num 0) (W.num 0) (W.num 0) (W.num 1) (W.num 2) κ b r)
    (c : M) :
    Asked W P c (W.num 0) Γ (W.num 0) (W.num 0) (Internal.pack W (W.num 2) κ b) κ r := by
  have d (x) : InternalIteration.Domain W.r P.ω c (W.num 0) x := by
    obtain ⟨_,_,_,_,_,gx,_,dg,_⟩ := atRoot (zf h) (zeroOmega h) c x
    exact dg _ _ gx
  let e := equivFull d
  let : Nonempty (Carrier W P c (W.num 0)) := ⟨e κ⟩
  have J := Copy.inclusion e (zfc h)
  have tr := InternalRecordTests.transfer J
  have ad := requestAdmissible (zf h) req
  have fl := (tr.common _ _ _ ad.1 (fun y _ => e.surjective y)).2.2 _ _ |>.mp req.2.2.2.1
  have ia := (Copy.transfer e (zfc h) (Uniform.inaccessible ()) (fun _ => κ)).mpr ad.2.1
  refine ⟨Copy.world W e,inferInstance,fun _ _ => Iff.rfl,_,Copy.defined e (zfc h) dh,
    e Γ,e (W.num 0),e (W.num 0),e (W.num 1),e (W.num 2),e b,e κ,e r,
    atRoot (zf h) (zeroOmega h) c Γ,rfl,rfl,
    (InternalRecordTests.succ J _ _).mp (W.succ 0),(InternalRecordTests.succ J _ _).mp (W.succ 1),
    rfl,?_,?_,fl,rfl,(tr.elastic _ _).mp req.2.2.2.2.1,ia,ad.2.2⟩
  · exact (tr.pack _ _ _) ▸ (J.gv _ _ _).mpr gv
  · exact congrArg Subtype.val (tr.pack _ _ _).symm

theorem rootRealization (h : assumptions W P A) (dh : Defined W H)
    (cc : Code W c) (init : start W P H L L₁ κ b) (sl : Internal.Succ W L L₁) :
    Realization W P c (W.num 1) L (W.num 0) (W.num 0) (Internal.pack W (W.num 2) κ b) false := by
  let e := equivFull (full h cc (.inr rfl))
  let : Nonempty (Carrier W P c (W.num 1)) := ⟨e κ⟩
  have J := Copy.inclusion e (zfc h)
  have tr := InternalRecordTests.transfer J
  have im (x) : ImageAt W P c (W.num 1) x x :=
    (mapIff h cc (.inr rfl) x x).mpr ⟨.inl ((oneMem W _).mpr rfl),rfl⟩
  let v : Fin 2 → M := ![P.S,L]
  refine ⟨Copy.world W e,inferInstance,fun _ _ => Iff.rfl,_,Copy.defined e (zfc h) dh,
    e P.S,e L,e P.δ,e (W.num 0),e (W.num 1),e (W.num 2),e (vectorCode W 2 v),e L₁,e κ,e b,
    im _,im _,rfl,rfl,congrArg Subtype.val (tr.pack _ _ _).symm,
    (InternalRecordTests.succ J _ _).mp (W.succ 0),(InternalRecordTests.succ J _ _).mp (W.succ 1),
    ?_,Copy.real e (zfc h) init,?_,?_,?_⟩
  · exact (InternalRecordTests.succ J _ _).mp sl
  · exact (tr.get _ _ _).mp (vectorGet (zf h) v 0)
  · exact (tr.get _ _ _).mp (vectorGet (zf h) v 1)
  · exact fun i hi => (W.zero i.val hi).elim

end Duplicate

theorem graphZero {g : M} (F : modelsZF W.r) (hg : graphOn W.r g (W.num 0)) : g = W.num 0 := by
  apply setExt F
  intro t
  refine iff_of_false (fun ht => ?_) (W.zero t)
  obtain ⟨i,hi,_⟩ := hg.2 t ht
  exact W.zero i hi

open Duplicate in
theorem extendZero {H : {C // Hierarchy W C}} {T L L₁ R Γ s c a q G : M}
    (h : assumptions W P A) (dh : Defined W H) (ls : listing W P T)
    (ind : indiscernibles W P H L L₁) (hc : construction W P H T L L₁ R Γ)
    (pref : Prefix W P T L R Γ (W.num 0) s c a q G) :
    ∃ c' o g u κ r, Extension W P T L Γ (W.num 0) s c a q G c' o g u κ r := by
  have F := zf h
  have hz := zeroOmega h
  obtain ⟨_,ss,⟨_,_,_,gt,zv,av,_⟩,_,_,gq,_⟩ := pref
  obtain rfl := vals gt av zv
  obtain rfl := graphZero F gq
  obtain rfl := graphZero F ss.1
  obtain ⟨_,_,_,zr,_,rule⟩ := hc
  obtain ⟨k,v,t,l,m,κ,b,r,tg,ft,fv,_,gv,req,_,root,_⟩ :=
    rule _ _ zr (emptySeq (W := W) P.X).1
  obtain rfl := vals ls.1 tg ls.2.1
  obtain rfl := graphDomain F ft.1 (emptySeq (W := W) P.ω).1
  obtain rfl := graphZero F fv.1
  obtain rfl := succEq F req.1 (W.succ 0)
  obtain rfl := succEq F req.2.1 (W.succ 1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sl,_⟩ := ind
  obtain ⟨c',gc',ec'⟩ := constantGraph F (W.num 1) (W.num 0)
  have cc : Code W c' := ⟨gc',(ec' _ _).mpr ⟨(oneMem W _).mpr rfl,rfl⟩⟩
  have same : InternalEvaluation.Same W.r c c' (W.num 0) := fun i hi => (W.zero i hi).elim
  have im (x) : ImageAt W P c' (W.num 1) x x :=
    (mapIff h cc (.inr rfl) x x).mpr ⟨.inl ((oneMem W _).mpr rfl),rfl⟩
  refine ⟨c',W.num 1,W.num 0,_,κ,r,W.succ 0,same,stableOfSame F (D01_09e1.omega h) hz same,
    ⟨oneOmega h,D01_09e1.omega h,gc',?_⟩,fun i b k ρ f _ he => (inactive F cc i b k ρ f he).elim,
    Duplicate.table h cc,_,_,_,⟨tg,ft,hz,.inr rfl,fv.1,fun _ => id⟩,
    rootAsked h dh gv req c,?_,⟨fun _ => ⟨pad cc,rfl⟩,fun hn => (hn rfl).elim⟩,
    rootRealization h dh cc (root rfl) sl,fun _ => im,fun hn => (hn rfl).elim⟩
  · intro i hi
    obtain rfl := (oneMem W _).mp hi
    exact .inl (pad cc)
  · obtain ⟨f,η,ht⟩ := requestWitness h req.2.2.1
    obtain ⟨_,ff,y,sy,ny⟩ := ht.1
    obtain rfl := graphZero F ff.1
    exact ⟨full h cc (.inr rfl) _,_,_,y,im _,im _,ff,sy,ny⟩


/-- Internal set choice for a definable relation whose input keys are
bounded. The preliminary choice bounds a family of candidates. Rechoose
by the first successful index in one enumeration of that family. -/
theorem selectBounded {T L R Γ B : M} (Z : SetTheory.models W.r Core.ZFC)
    (d : Def₂ W.r (Step W P T L R Γ))
    (bound : ∀ x y, Step W P T L R Γ x y → W.r x B) :
    Selection W P T L R Γ := by
  have F : modelsZF W.r := fun _ p => Z _ (.inr p)
  have ac := Z _ (.inl (show Core.choiceAx = Core.choiceAx from rfl))
  obtain ⟨D,hd⟩ := TypeArchive.cutSet F B (P := fun x => ∃ y, Step W P T L R Γ x y)
    (D.ex (d (some ()) none))
  have dom (x) : W.r x D ↔ ∃ y, Step W P T L R Γ x y :=
    (hd x).trans ⟨And.right,fun ⟨y,s⟩ => ⟨bound x y s,y,s⟩⟩
  obtain ⟨g,gg,sel⟩ := Factor.Tree.select F ac D _ d (fun x => (dom x).mp)
  obtain ⟨Y,hy⟩ := (existsRange W.r F g).exists
  obtain ⟨α,⟨⟨oa,⟨u,gu,ran,inj⟩,_⟩,_⟩,_⟩ := cardinalExists W.r F ac Y
  obtain ⟨f,gf,inv⟩ := Factor.Tree.select F ac α (fun i y => graphValue W.r u y i)
    (fun i j => dgraph u j i) (fun i => (ran i).mp)
  let works (x i) := ∃ y, graphValue W.r f i y ∧ Step W P T L R Γ x y
  have dw : Def₂ W.r works := by
    intro β i j
    exact Reflection.D.ex ((dgraph f (some j) none).and (d (some i) none))
  have existsIndex (x) (hx : W.r x D) : ∃ i, isOrdSet W.r i ∧ works x i := by
    obtain ⟨y,yv⟩ := (gg.1.2 x hx).exists
    obtain ⟨i,gi⟩ := (gu.1.2 y ((hy y).mpr ⟨x,yv⟩)).exists
    have ia := (ran i).mpr ⟨y,gi⟩
    obtain ⟨z,gz⟩ := (gf.1.2 i ia).exists
    obtain rfl := inj y z i gi (inv _ _ gz)
    exact ⟨i,ordMember oa ia,_,gz,sel _ _ yv⟩
  let pick (x y) := ∃ i, Least W.r (works x) i ∧ graphValue W.r f i y
  have dp : Def₂ W.r pick := by
    intro β i j
    exact Reflection.D.ex ((leastDef dw (some i) none).and (dgraph f none (some j)))
  obtain ⟨J,gJ,hJ⟩ := Factor.Tree.select F ac D pick dp (by
    intro x hx
    obtain ⟨i,li,_⟩ := least F (P := works x)
      ((dw true false).sub (fun i => if i then .inr x else .inl ())) (existsIndex x hx)
    obtain ⟨y,gy,_⟩ := li.2.1
    exact ⟨y,i,li,gy⟩)
  refine ⟨d,α,f,D,J,oa,gf,gJ,dom,?_⟩
  intro x y xy
  obtain ⟨i,⟨_,⟨z,gz,sz⟩,first⟩,gy⟩ := hJ _ _ xy
  obtain rfl := vals gf gz gy
  exact ⟨sz,i,gy,fun j z ji jz s => first j ji ⟨z,jz,s⟩⟩


section Append
variable {c a b k r g o : M}

theorem activeValue (F : modelsZF W.r) :
    Active W.r c a b k r g ↔ graphValue W.r c a (W.pair b (W.pair k (W.pair r g))) := by
  constructor
  · rintro ⟨x,y,z,v,p,q,t⟩
    rwa [← (pairExists W.r F r g).unique t (W.pairs _ _),
      ← (pairExists W.r F k z).unique q (W.pairs _ _),
      ← (pairExists W.r F b y).unique p (W.pairs _ _)]
  exact fun v => ⟨_,_,_,v,W.pairs _ _,W.pairs _ _,W.pairs _ _⟩

theorem activeUnique (F : modelsZF W.r) {i B K R G : M} (gc : graphOn W.r c a)
    (u : Active W.r c i b k r g) (v : Active W.r c i B K R G) :
    b = B ∧ k = K ∧ r = R ∧ g = G := by
  simpa only [pairEq] using vals gc ((activeValue F).mp u) ((activeValue F).mp v)

/-- The bound is computed over the internal index set, even when it is
externally nonstandard. The last active support suffices. -/
theorem previousBound (h : assumptions W P A) (fin : InternalIteration.Finite W.r P.ω c a)
    (bd : Bounds W P c a) :
    ∃ z, W.r z P.δ ∧ ∀ i b k r g, W.r i a → Active W.r c i b k r g → Le W.r r z := by
  have F := zf h
  let good (t : M) := ∃ z, W.r z P.δ ∧ ∀ i b k r g, W.r i t →
    W.r i a → Active W.r c i b k r g → Le W.r r z
  have defgood : D W.r (fun s : Unit → M => good (s ())) := by
    unfold good Active Le
    repeat' first
      | refine dgraph _ _ _ | refine dKur _ _ _ | refine dparam _ _
      | refine D.mem _ _ _ | refine deq _ _ _
      | apply D.all | apply D.ex | apply D.and | apply D.imp | apply dor
  have all := Factor.Tree.inductionOn F (D01_09e1.omega h) good defgood (by
    intro z hz
    exact ⟨P.θ,h.2.2.2.2.2.2.2.2.2.2.2.2.1,fun i _ _ _ _ hi => (hz i hi).elim⟩) (by
    rintro t u _ tu ⟨z,zd,old⟩
    by_cases more : W.r t a ∧ ∃ b k r g, Active W.r c t b k r g
    · obtain ⟨ta,b,k,r,g,act⟩ := more
      refine ⟨r,(bd t b k r g ta act).2,?_⟩
      intro i B K R G iu ia v
      rcases (tu i).mp iu with it|rfl
      · rcases fin.2.2.2 t ta with ⟨x,xv,ex⟩|⟨b',k',r',g',w,_,_,_,inc⟩
        · have eq := vals fin.2.2.1 xv ((activeValue F).mp act)
          obtain ⟨s,_,_,_,hs⟩ := W.pairs b (W.pair k (W.pair r g))
          exact (ex s (eq.symm ▸ (hs s).mpr (.inl rfl))).elim
        obtain ⟨_,_,rfl,_⟩ := activeUnique F fin.2.2.1 act w
        exact .inl (inc i B K R G it v)
      exact .inr (activeUnique F fin.2.2.1 v act).2.2.1
    · refine ⟨z,zd,?_⟩
      intro i B K R G iu ia v
      rcases (tu i).mp iu with it|rfl
      · exact old i B K R G it ia v
      exact (more ⟨ia,B,K,R,G,v⟩).elim)
  obtain ⟨z,zd,ok⟩ := all a fin.1
  exact ⟨z,zd,fun i B K R G ia => ok i B K R G ia ia⟩

theorem appendValue (F : modelsZF W.r) (gc : graphOn W.r c a)
    (ao : Next W.r a o) (x : M) :
    ∃ d, graphOn W.r d o ∧ InternalEvaluation.Same W.r c d a ∧ graphValue W.r d a x := by
  let rel (i y : M) := graphValue W.r c i y ∨ i = a ∧ y = x
  have dr : Def₂ W.r rel := fun i j => dor (dgraph c i j)
    ((teq i (tconst a)).and (teq j (tconst x)))
  obtain ⟨_,p,v,hp⟩ := D.binary (R := rel) (dr true false)
  obtain ⟨d,gd,ed⟩ := (exactGraph W.r F p v o (by
    intro i io
    simp only [hp]
    rcases (ao i).mp io with ia|rfl
    · obtain ⟨y,gy⟩ := (gc.1.2 i ia).exists
      exact ⟨y,.inl gy,fun z e => e.elim (fun gz => vals gc gz gy)
        (fun t => (irreflSet F a (t.1 ▸ ia)).elim)⟩
    exact ⟨x,.inr ⟨rfl,rfl⟩,fun z e => e.elim
      (fun gz => (irreflSet F i ((gc.1.1 i).mpr ⟨z,gz⟩)).elim) And.right⟩)).exists
  refine ⟨d,gd,?_,(ed a x).mpr ⟨(ao a).mpr (.inr rfl),(hp a x).mpr (.inr ⟨rfl,rfl⟩)⟩⟩
  intro i ia y
  rw [ed,hp]
  exact ⟨fun g => ⟨(ao i).mpr (.inl ia),.inl g⟩,fun t => t.2.elim id
    (fun e => (irreflSet F a (e.1 ▸ ia)).elim)⟩
end Append

/-- Append one legal extender and preserve all previously verified marks,
including marks whose first intervening steps are pads. -/
theorem appendActive {c a b k ρ g : M} (h : assumptions W P A)
    (fin : InternalIteration.Finite W.r P.ω c a) (bd : Bounds W P c a)
    (ba : Le W.r b a) (tk : W.r P.θ k) (rd : W.r ρ P.δ)
    (ok : Legal W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω c b) P.ω k ρ g)
    (mark : ∀ d, InternalEvaluation.Same W.r c d a → Mark W.r d a b k)
    (inc : ∀ i u t r f, W.r i a → Active W.r c i u t r f → W.r r ρ) :
    ∃ d o, Next W.r a o ∧ InternalEvaluation.Same W.r c d a ∧
      InternalEvaluation.Stable W.r P.ω c d a ∧ InternalIteration.Finite W.r P.ω d o ∧
      Bounds W P d o ∧ Active W.r d a b k ρ g ∧ Mark W.r d a b k := by
  have F := zf h
  obtain ⟨o,ho,ao⟩ := fin.2.1.1.2 a fin.1
  obtain ⟨d,gd,s,gv⟩ := appendValue F fin.2.2.1 ao (W.pair b (W.pair k (W.pair ρ g)))
  have ac := (activeValue F).mpr gv
  have st := stableOfSame F fin.2.1 fin.1 s
  have dom {i} (ia : Le W.r i a) :
      InternalIteration.Domain W.r P.ω d i = InternalIteration.Domain W.r P.ω c i :=
    funext fun x => propext ((st.1 i ia).1 x).symm
  have tr := ((omegaOrder W.r F P.ω fin.2.1).2 a fin.1).1
  refine ⟨d,o,ao,s,st,⟨ho,fin.2.1,gd,?_⟩,?_,ac,mark d s⟩
  · intro i io
    rcases (ao i).mp io with ia|rfl
    · rcases fin.2.2.2 i ia with pad|⟨u,t,r,f,act,ui,leg,mk,up⟩
      · exact .inl ((samePad s ia).mp pad)
      have ua : W.r u a := ui.elim (tr i ia u) (fun e => e.symm ▸ ia)
      refine .inr ⟨u,t,r,f,(sameActive s ia u t r f).mp act,ui,?_,?_,?_⟩
      · rwa [dom (.inl ia),dom (.inl ua)]
      · intro ui'
        obtain ⟨j,v,l,w,z,uj,ji,jact,tw,pads⟩ := mk ui'
        have ja := tr i ia j ji
        exact ⟨j,v,l,w,z,uj,ji,(sameActive s ja _ _ _ _).mp jact,tw,
          fun p up' pj => (samePad s (tr j ja p pj)).mp (pads p up' pj)⟩
      · exact fun j v l w z ji e => up j v l w z ji
          ((sameActive s (tr i ia j ji) _ _ _ _).mpr e)
    refine .inr ⟨_,_,_,_,ac,ba,?_,mark d s,?_⟩
    · rwa [dom (.inr rfl),dom ba]
    exact fun j v l w z ji e => inc j v l w z ji ((sameActive s ji _ _ _ _).mpr e)
  · intro i u t r f io act
    rcases (ao i).mp io with ia|rfl
    · exact bd i u t r f ia ((sameActive s ia _ _ _ _).mpr act)
    obtain ⟨_,rfl,rfl,_⟩ := activeUnique F gd act ac
    exact ⟨tk,rd⟩


section Agreement
variable {c a b k ρ g : M}

/-- For a fixed set x, one covering calculation presents its domain test
at all relevant stages. This avoids external induction on internal naturals. -/
theorem domainTrace (_F : modelsZF W.r) {o : M}
    (ev : InternalEvaluation.Evaluated W.r o c a) (x : M) :
    ∃ D, ∀ i, Le W.r i a → (InternalIteration.Domain W.r o c i x ↔
      ∃ T, graphValue W.r D i T ∧ W.r x T) := by
  obtain ⟨s,hs,_,_,_⟩ := W.pairs x x
  obtain ⟨v,D,U,cv,cover,_⟩ := ev.bounds s
  refine ⟨D,?_⟩
  intro i ia
  constructor
  · intro dx
    obtain ⟨d,ad,gd⟩ := cv.2.1
    obtain ⟨T,gt⟩ := (gd.1.2 i ((ad i).mpr ia)).exists
    exact ⟨T,gt,cover.2 i T ia gt x ((hs x).mpr (.inl rfl)) dx⟩
  · rintro ⟨T,gt,xt⟩
    exact ev.restrictCut _ _ _ cv i T ia gt x xt

/-- Propagate membership through the interval [b,a] using a set trace. -/
theorem alongInterval (h : assumptions W P A) (ha : W.r a P.ω) (ba : W.r b a)
    (ev : InternalEvaluation.Evaluated W.r P.ω c a) (x : M)
    (steps : ∀ i j, Le W.r b i → W.r i a → Next W.r i j →
      (InternalIteration.Domain W.r P.ω c i x ↔ InternalIteration.Domain W.r P.ω c j x)) :
    InternalIteration.Domain W.r P.ω c a x ↔ InternalIteration.Domain W.r P.ω c b x := by
  have F := zf h
  have facts := omegaOrder W.r F P.ω (D01_09e1.omega h)
  obtain ⟨D,trace⟩ := domainTrace F ev x
  let seen (i) := ∃ T, graphValue W.r D i T ∧ W.r x T
  let ok (i) := Le W.r i a → Le W.r b i → (seen i ↔ seen b)
  have ds {α : Type} (i : α) : Reflection.D W.r (fun s => seen (s i)) := by
    exact Reflection.D.ex ((dgraph D (some i) none).and
      ((Reflection.D.mem W.r true false).sub (fun j => if j then .inr x else .inl none)))
  have dok : Reflection.D W.r (fun s : Unit → M => ok (s ())) := by
    apply Reflection.D.imp
    · exact dor (dparam () a) (teq () (tconst a))
    apply Reflection.D.imp
    · exact dor ((Reflection.D.mem W.r true false).sub
        (fun j => if j then .inr b else .inl ())) ((teq () (tconst b)).cong fun _ => eq_comm)
    exact diff (ds ()) ((ds ()).sub (fun _ => .inr b))
  have result : ∀ i, W.r i P.ω → ok i := by
    apply Factor.Tree.inductionOn F (D01_09e1.omega h) ok dok
    · intro z ez _ bz
      rcases bz with bz|rfl
      · exact (ez b bz).elim
      exact Iff.rfl
    intro i j hi ij ih ja bj
    rcases bj with bj|rfl
    · have bi : Le W.r b i := (ij b).mp bj
      have ia : W.r i a := by
        have il := (ij i).mpr (.inr rfl)
        exact ja.elim (fun lt => (facts.2 a ha).1 j lt i il) (fun e => e ▸ il)
      exact (trace j ja).symm.trans ((steps i j bi ia ij).symm.trans
        ((trace i (.inl ia)).trans (ih (.inl ia) bi)))
    exact Iff.rfl
  exact (trace a (.inr rfl)).trans ((result a ha (.inr rfl) (.inl ba)).trans
    (trace b (.inl ba)).symm)

/-- The first intervening strength already suffices for agreement.
An active step after it has strictly greater support by niceness. -/
theorem intervalAgreement (h : assumptions W P A)
    (fin : InternalIteration.Finite W.r P.ω c a)
    (ev : InternalEvaluation.Evaluated W.r P.ω c a)
    (pads : ∀ i j, W.r i a → Next W.r i j → Pad W.r c i → ∀ x,
      InternalIteration.Domain W.r P.ω c j x ↔ InternalIteration.Domain W.r P.ω c i x)
    (adj : ∀ i j u t r f, W.r i a → Next W.r i j → Active W.r c i u t r f →
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c i)
        (InternalIteration.Domain W.r P.ω c j) r)
    {p : M} (first : Active W.r c b p k ρ g) :
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω c b) ρ := by
  have ba := (fin.2.2.1.1.1 b).mpr ⟨_,(activeValue (zf h)).mp first⟩
  intro ranks hr dr x α rx lt
  apply alongInterval h fin.1 ba ev
  intro i j bi ia ij
  rcases bi with bi|rfl
  · rcases fin.2.2.2 i ia with pad|⟨u,t,r,f,act,_,leg,_,inc⟩
    · exact (pads i j ia ij pad x).symm
    have sr := inc _ _ _ _ _ bi first
    have or' := leg.2.2.2.2.2.2.1.1
    exact adj i j u t r f ia ij act ranks hr dr x α rx (or'.1 _ sr _ lt)
  exact adj _ _ _ _ _ _ ia ij first ranks hr dr x α rx lt
end Agreement

/-- Rank agreement supplies exactly the powerset agreement required to
apply an extender to the earlier parent. -/
theorem changeLegal (F : modelsZF W.r) {S U : Set M} {o k r g l : M}
    (ol : PreExtender.IsOrdinal W.r l) (kl : W.r k l)
    (ag : InternalStages.AgreeBelow W.r S U l)
    (ok : Legal W.r S S o k r g) : Legal W.r S U o k r g := by
  obtain ⟨p,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 _ (ord ol)).exists
  have same (x) (v : inV W x l) : S x ↔ U x := by
    obtain ⟨z,hz⟩ := (V.1.1 x).exists
    exact ag _ V.1 (fun i j => drel p i j) x z hz (((V.2.2.2.1 l K hK).2.2.2.2.2 x z hz).mp
      ((inVIff F V hK x).mp v))
  have ko := (ordinalRealize W.r (fun _ => k) ()).2.1.mpr (ordMember (ord ol) kl)
  exact ⟨ok.1,ok.2.1,ok.2.2.1,(same k (ordinalInV F ol kl)).mp ok.1,ok.2.2.2.2.1,
    fun X sub => same X (buildV F ol kl fun y hy => ordinalInV F ko (sub y hy)),ok.2.2.2.2.2.2⟩

/-- Locate the precise earlier odd stage by the prefix of the listed word.
Its upper bound follows directly from the active entry in the history. -/
theorem parentSource {T L R Γ n s c a q G j x m τ d t k h v : M}
    (hyp : assumptions W P A) (ls : listing W P T)
    (pref : Prefix W P T L R Γ n s c a q G)
    (jn : W.r j n) (tj : graphValue W.r T j v) (ct : cut W.r t h v)
    (hk : Next W.r h k)
    (entry : graphValue W.r q j (W.pair x (Internal.pack W m τ d))) :
    ∃ b f u p K ρ g, Previous W T t k n j h b ∧ W.r b a ∧ graphValue W.r G j f ∧
      cut W.r s h u ∧ Section W P c b h u v f ∧
      Realization W P c b L h f (Internal.pack W m τ d) true ∧
      Active W.r c b p K ρ g ∧ aboveOmega W τ ρ ∧
      ∀ c', InternalEvaluation.Same W.r c c' a → Mark W.r c' a b τ := by
  have F := zf hyp
  obtain ⟨i,b,e,h',u,v',f,_,w,m',τ',d',_,K,ρ,g,tw,ib,_,⟨gv,sv,_,_,cu⟩,
    gf,_,wq,ew,_,_,sec,_,real,⟨p,act,_⟩,high,_⟩ := pref.2.2.2.2.2.2.2.2 j jn
  obtain rfl := vals ls.1 gv tj
  obtain rfl := graphDomain F sv.1 ct.1
  have eq := (W.pair_injective (vals pref.2.2.2.2.2.1 entry wq)).2.trans ew
  simp only [Internal.pack,pairEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  subst w
  have ba := (pref.2.2.2.1.2.2.1.1.1 b).mpr ⟨_,(activeValue F).mp act⟩
  refine ⟨b,f,u,p,K,ρ,g,⟨jn,hk,⟨_,tj,ct⟩,i,tw,ib⟩,ba,gf,cu,sec,real,act,high,?_⟩
  intro c' same _
  have fac := omegaOrder W.r F _ (D01_09e1.omega hyp)
  have ob := (fac.2 b (fac.1 _ pref.2.2.2.1.1 b ba)).1
  have or' := ordMember hyp.1.1.1 (pref.2.2.2.2.1 b p K ρ g ba act).2
  obtain ⟨l,_,tl,lr⟩ := high
  refine ⟨b,p,K,ρ,g,.inr rfl,ba,(sameActive same ba _ _ _ _).mp act,or'.1 _ lr _ tl,?_⟩
  intro z zb bz
  rcases zb with zb|rfl
  · exact (irreflSet F b (ob _ bz _ zb)).elim
  · exact (irreflSet F _ bz).elim


/-- Assembly at a positive round. The local evaluation and consecutive
agreement hypotheses describe the already built prefix. Only supplier-side
legality is required for the proposed new entry. -/
theorem applyToParent {T L R Γ n s c a q G j x m τ d t k h v ρ f : M}
    (hyp : assumptions W P A) (ls : listing W P T)
    (pref : Prefix W P T L R Γ n s c a q G)
    (jn : W.r j n) (tj : graphValue W.r T j v) (ct : cut W.r t h v)
    (hk : Next W.r h k) (entry : graphValue W.r q j (W.pair x (Internal.pack W m τ d)))
    (ev : InternalEvaluation.Evaluated W.r P.ω c a)
    (pads : ∀ i j, W.r i a → Next W.r i j → Pad W.r c i → ∀ x,
      InternalIteration.Domain W.r P.ω c j x ↔ InternalIteration.Domain W.r P.ω c i x)
    (adj : ∀ i j u t r f, W.r i a → Next W.r i j → Active W.r c i u t r f →
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c i)
        (InternalIteration.Domain W.r P.ω c j) r)
    (tk : W.r P.θ τ) (rd : W.r ρ P.δ)
    (ok : Legal W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω c a) P.ω τ ρ f)
    (inc : ∀ i u t r g, W.r i a → Active W.r c i u t r g → W.r r ρ) :
    ∃ c' o b u y l, Next W.r a o ∧ InternalEvaluation.Same W.r c c' a ∧
      InternalEvaluation.Stable W.r P.ω c c' a ∧ InternalIteration.Finite W.r P.ω c' o ∧
      Bounds W P c' o ∧ Active W.r c' a b τ ρ f ∧ Mark W.r c' a b τ ∧
      Previous W T t k n j h b ∧ W.r b a ∧ graphValue W.r G j y ∧
      cut W.r s h u ∧ Section W P c b h u v y ∧
      Realization W P c b L h y (Internal.pack W m τ d) true ∧
      TypeRecords.Domain W l ∧ W.r τ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c' a)
        (InternalIteration.Domain W.r P.ω c' b) l := by
  obtain ⟨b,y,u,p,K,r,g,prev,ba,gy,cu,sec,real,act,⟨l,hl,tl,lr⟩,mark⟩ :=
    parentSource hyp ls pref jn tj ct hk entry
  have fin := pref.2.2.2.1
  have bd := pref.2.2.2.2.1
  have agr := intervalAgreement hyp fin ev pads adj act
  have or' := ordMember hyp.1.1.1 (bd _ _ _ _ _ ba act).2
  have smaller : InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω c b) l :=
    fun R hR dr x α rx al => agr R hR dr x α rx (or'.1 _ lr _ al)
  have legal := changeLegal (zf hyp) hl.1 tl smaller ok
  obtain ⟨c',o,ao,same,st,fin',bd',ac,mk⟩ :=
    appendActive hyp fin bd (.inl ba) tk rd legal mark inc
  refine ⟨c',o,b,u,y,l,ao,same,st,fin',bd',ac,mk,prev,ba,gy,cu,sec,real,hl,tl,?_⟩
  intro R hR dr z α rz al
  exact ((st.1 a (.inr rfl)).1 z).symm.trans ((smaller R hR dr z α rz al).trans
    ((st.1 b (.inl ba)).1 z))


section Sections
open TypeArchive
variable {N B : Type u} [Nonempty N] [Nonempty B] {U : World N} {V : World B}
  {j : M ↪ B} {e : N ↪ B}

theorem seqUp (J : Inclusion W V j) {X k s : M} (seq : Omega.finiteSeq W.r X k s) :
    Omega.finiteSeq V.r (j X) (j k) (j s) := by
  refine ⟨J.graph seq.1,?_⟩
  intro a y ay
  obtain ⟨p,hp,t⟩ := ay
  obtain ⟨q,hq,rfl⟩ := (J.members _ _).mp hp
  obtain ⟨i,_,z,qz⟩ := seq.1.2 q hq
  have eq := (pairExists W.r J.ground i z).unique qz (W.pairs _ _)
  have matchPair := (congrArg j eq).trans (J.pair i z)
  have yz := ((pairEquality V.r J.outer _ _ _ _ _ _ t (V.pairs (j i) (j z))).mp matchPair).2
  rw [yz,J.mem]
  exact seq.2 _ _ ⟨q,hq,qz⟩

theorem syncUp (J : Inclusion W V j) {Q : Data B} {k s t q : M}
    (ex : j P.X = Q.X) (eo : j P.ω = Q.ω) (ey : j P.Y = Q.Y)
    (sq : sync W P k s t q) : sync V Q (j k) (j s) (j t) (j q) := by
  refine ⟨ex ▸ seqUp J sq.1,eo ▸ seqUp J sq.2.1,ey ▸ seqUp J sq.2.2.1,?_⟩
  intro i hi
  obtain ⟨i,hik,rfl⟩ := (J.members _ _).mp hi
  obtain ⟨a,b,ga,gb,gab⟩ := sq.2.2.2 i hik
  exact ⟨j a,j b,(J.gv _ _ _).mpr ga,(J.gv _ _ _).mpr gb,by rw [← J.pair,J.gv]; exact gab⟩

theorem nodeUp (J : Inclusion W V j) {S k q g : M} (ng : node W.r S k q g) :
    node V.r (j S) (j k) (j q) (j g) := by
  obtain ⟨p,hp,gp,vals⟩ := ng
  refine ⟨j p,(J.mem _ _).mpr hp,J.graph gp,?_⟩
  intro i hi
  obtain ⟨i,hik,rfl⟩ := (J.members _ _).mp hi
  obtain ⟨a,b,c,ga,gb,gc,kc⟩ := vals i hik
  obtain rfl := (pairExists W.r J.ground a b).unique kc (W.pairs _ _)
  exact ⟨j a,j b,_,(J.gv _ _ _).mpr ga,(J.gv _ _ _).mpr gb,
    by rw [← J.pair,J.gv]; exact gc,V.pairs _ _⟩

theorem nodeSeq (F : modelsZF W.r) {o Y γ S k q g : M}
    (treeS : tree W.r o Y γ S) (gg : graphOn W.r g k) (ng : node W.r S k q g) :
    Omega.finiteSeq W.r γ k g := by
  obtain ⟨p,ps,_,atp⟩ := ng
  obtain ⟨_,_,_,letters⟩ := treeS.1 p ps
  refine ⟨gg,?_⟩
  intro i y gy
  obtain ⟨_,b,c,_,gb,gc,kc⟩ := atp i ((gg.1.1 i).mpr ⟨y,gy⟩)
  obtain ⟨_,_,_,hγ,pc⟩ := letters i c gc
  rwa [vals gg gy gb,((pairEquality W.r F _ _ _ _ _ _ kc pc).mp rfl).2]

/-- Transfer the supplier's section and largest-ordinal tests to the odd
model. The two synchronized keys are identified in the ambient universe. -/
theorem realizeAcross {H : {C // Hierarchy W C}} {Q : Data N} {G : {C // Hierarchy U C}}
    {B₀ : N} {D : Data B} {k s t l m κ b r : M} {k' s' t' l' m' κ' b' : N}
    (hw : assumptions W P A) (hu : assumptions U Q B₀)
    (zv : SetTheory.models V.r Core.ZFC) (J : Inclusion W V j) (E : Inclusion U V e)
    (jx : j P.X = D.X) (jo : j P.ω = D.ω) (jy : j P.Y = D.Y)
    (ex : e Q.X = D.X) (eo : e Q.ω = D.ω) (ey : e Q.Y = D.Y)
    (ed : j P.δ = e Q.δ) (ek : j k = e k') (es : j s = e s') (et : j t = e t')
    (el : j l = e l') (em : j m = e m') (ekp : j κ = e κ') (eb : j b = e b')
    (seqS : Omega.finiteSeq U.r Q.X k' s') (seqT : Omega.finiteSeq U.r Q.ω k' t')
    (req : request W P H k s t l m κ b r)
    {h p η x τ d L f : N} (hk : Internal.Succ U h k')
    (ip : insertBeforeLast U k' l' m' p)
    (old : Internal.Realizes U G.val η Q.δ l' x τ d)
    (low : Internal.Lower U l' m' p κ' b' τ d)
    (hd : Internal.Get U x (U.num 0) Q.S) (last : Internal.Get U x k' L)
    (gf : graphOn U.r f h)
    (entries : ∀ i, U.r i h → ∃ z y, Internal.Succ U i z ∧ U.r z k' ∧
      graphValue U.r f i y ∧ Internal.Get U x z (U.pair i y)) :
    ∃ ν z g q, U.r ν η ∧ Internal.Succ U L ν ∧ Internal.Realizes U G.val ν Q.δ m' z κ' b' ∧
      Internal.Get U z l' L ∧ Internal.Get U z (U.num 0) Q.S ∧
      Omega.finiteSeq U.r Q.γ k' g ∧ sync U Q k' s' t' q ∧ node U.r Q.S k' q g ∧
      cut U.r g h f ∧ (∃ y, graphValue U.r g h y ∧ Internal.Get U z k' (U.pair h y)) ∧
      ∀ i, U.r i k' → ∃ j y, Internal.Succ U i j ∧ U.r j l' ∧
        graphValue U.r g i y ∧ Internal.Get U z j (U.pair i y) := by
  obtain ⟨_,q,sq,_,_,test⟩ := InternalLiftTests.requestTransfer.{u,u,u} hw _ _ _ _ _ _ _ _ req
  obtain ⟨q',sq'⟩ := synchronize hu seqS seqT
  have s1 := syncUp J jx jo jy sq
  rw [ek,es,et] at s1
  have qe := syncEq J.outer s1 (syncUp E ex eo ey sq')
  have tests := test U V (zfc hu) zv j e J.members E.members Q G k' l' m' κ' b' q'
    ed ek el em ekp eb qe
  have kl : Internal.Succ U k' l' :=
    (InternalRecordTests.succ E _ _).mpr (by rw [← ek,← el]; exact (InternalRecordTests.succ J _ _).mp req.1)
  have ko : U.r k' Q.ω := by
    rw [← E.mem,← ek,eo,← jo,J.mem]
    exact req.2.2.1.2.1
  have zk : U.r (U.num 0) k' := by
    have fac := omegaOrder U.r (zf hu) _ (D01_09e1.omega hu)
    have ho := fac.1 _ ko h ((hk h).mpr (.inr rfl))
    rcases (fac.2 h ho).2.2.2.1 _ (Duplicate.zeroOmega hu) with a|a|a
    · exact (hk _).mpr (.inl a)
    · exact (hk _).mpr (.inr a)
    exact (U.zero h a).elim
  obtain ⟨ν,z,g,lt,su,rz,gl,gs,gg,ng,cf,y,slots⟩ :=
    realizeInsertion (zfc hu) G.property hk kl zk ip old low hd last gf entries tests
  have tr : tree U.r Q.ω Q.Y Q.γ Q.S := hu.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  exact ⟨ν,z,g,q',lt,su,rz,gl,gs,nodeSeq (zf hu) tr gg ng,sq',ng,cf,y,slots⟩
end Sections

/-- Reduce the set bound for choice to the iteration codes, individual
replies and individual sections. No bound on the choice outputs is needed. -/
theorem selectFromRanges {T L R Γ C D Y : M} (h : assumptions W P A)
    (ds : Def₂ W.r (Step W P T L R Γ))
    (codes : ∀ n s c a q G, Prefix W P T L R Γ n s c a q G → W.r c C)
    (ranges : ∀ n s c a q G, Prefix W P T L R Γ n s c a q G →
      ∀ i x w g, W.r i n → graphValue W.r q i (W.pair x w) →
        graphValue W.r G i g → W.r w D ∧ W.r g Y) :
    Selection W P T L R Γ := by
  have F := zf h
  have om := D01_09e1.omega h
  obtain ⟨X,hx⟩ := (finiteSequences W.r F _ om P.X).1.exists
  obtain ⟨Z,hz⟩ := (existsProduct W.r F P.X D).exists
  obtain ⟨Q,hq⟩ := (finiteSequences W.r F _ om Z).1.exists
  obtain ⟨U,hu⟩ := (finiteSequences W.r F _ om Y).1.exists
  obtain ⟨B₀,h₀⟩ := (existsProduct W.r F Q U).exists
  obtain ⟨B₁,h₁⟩ := (existsProduct W.r F P.ω B₀).exists
  obtain ⟨B₂,h₂⟩ := (existsProduct W.r F C B₁).exists
  obtain ⟨B₃,h₃⟩ := (existsProduct W.r F X B₂).exists
  obtain ⟨B,hB⟩ := (existsProduct W.r F P.ω B₃).exists
  apply selectBounded (B := B) (zfc h) ds
  rintro _ _ ⟨n,s,c,a,q,G,_,_,_,_,_,_,rfl,_,pr,_⟩
  obtain ⟨no,ss,_,fin,_,gq,gg,_,hist⟩ := id (show Prefix W P T L R Γ n s c a q G from pr)
  have both (i) (hi : W.r i n) : ∃ v g, graphValue W.r q i v ∧ graphValue W.r G i g ∧
      W.r v Z ∧ W.r g Y := by
    obtain ⟨_,_,_,_,_,_,g,x,w,_,_,_,_,_,_,_,_,_,_,_,vg,vx,vw,_⟩ := hist i hi
    obtain ⟨wd,gy⟩ := ranges _ _ _ _ _ _ pr i x w g hi vw vg
    exact ⟨_,_,vw,vg,(hz _).mpr ⟨x,ss.2 _ _ vx,w,wd,W.pairs _ _⟩,gy⟩
  have qQ : W.r q Q := by
    refine (hq _).mpr ⟨n,no,gq,?_⟩
    intro i v gv
    obtain ⟨_,_,vv,_,vz,_⟩ := both i ((gq.1.1 i).mpr ⟨_,gv⟩)
    rwa [vals gq gv vv]
  have gU : W.r G U := by
    refine (hu _).mpr ⟨n,no,gg,?_⟩
    intro i g vg
    obtain ⟨_,_,_,gv,_,gy⟩ := both i ((gg.1.1 i).mpr ⟨_,vg⟩)
    rwa [vals gg vg gv]
  refine (hB _).mpr ⟨n,no,_,?_,W.pairs _ _⟩
  refine (h₃ _).mpr ⟨s,(hx _).mpr ⟨n,no,ss⟩,_,?_,W.pairs _ _⟩
  refine (h₂ _).mpr ⟨c,codes _ _ _ _ _ _ pr,_,?_,W.pairs _ _⟩
  refine (h₁ _).mpr ⟨a,fin.1,_,?_,W.pairs _ _⟩
  exact (h₀ _).mpr ⟨q,qQ,G,gU,W.pairs _ _⟩

/-- Extenders in finite prefixes are subsets of P(δ) × P(δ). The
supplier need only see the subsets in its own domain. -/
theorem extenderRange (h : assumptions W P A) :
    ∃ B, ∀ (S D : M → Prop) k r g, W.r r P.δ →
      Legal W.r S D P.ω k r g → W.r g B := by
  have F := zf h
  obtain ⟨U,pow⟩ := (powerSetSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) P.δ
  obtain ⟨V,prod⟩ := (existsProduct W.r F U U).exists
  obtain ⟨B,bd⟩ := (powerSetSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) V
  refine ⟨B,?_⟩
  rintro S D k r g rd ⟨_,_,_,_,kr,_,_,p,_,_,_,pres,_⟩
  obtain ⟨d,dom,gg⟩ := pres.1
  apply (bd g).mpr
  intro z hz
  obtain ⟨x,xd,y,xy⟩ := gg.2 z hz
  have sub := (pres.2.1 x y ⟨z,hz,xy⟩).2.1
  have tr := h.1.1.1.1
  have kd := tr _ rd _ kr
  exact (prod z).mpr ⟨x,(pow x).mpr (fun i hi => tr _ kd _ (((dom x).mp xd).2 i hi)),
    y,(pow y).mpr (fun i hi => tr _ rd _ (sub i hi)),xy⟩

/-- A common set of iteration codes for all lengths. The pad is
a separate entry, and the predecessor is bounded by the index. -/
theorem iterationRange (h : assumptions W P A) :
    ∃ C, ∀ c a, InternalIteration.Finite W.r P.ω c a → Bounds W P c a → W.r c C := by
  have F := zf h
  have om := D01_09e1.omega h
  have fac := omegaOrder W.r F _ om
  obtain ⟨B,bd⟩ := extenderRange h
  obtain ⟨D,d⟩ := (existsProduct W.r F P.δ B).exists
  obtain ⟨K,e⟩ := (existsProduct W.r F P.δ D).exists
  obtain ⟨V,v⟩ := (existsProduct W.r F P.ω K).exists
  obtain ⟨U,u⟩ := adjoin F V (W.num 0)
  obtain ⟨C,cc⟩ := (finiteSequences W.r F _ om U).1.exists
  refine ⟨C,?_⟩
  rintro c a ⟨ao,_,gc,nice⟩ bounds
  refine (cc c).mpr ⟨a,ao,gc,?_⟩
  intro i x gx
  have ia := (gc.1.1 i).mpr ⟨x,gx⟩
  apply (u x).mpr
  rcases nice i ia with ⟨z,gz,zero⟩|⟨b,k,r,g,act,bi,legal,_⟩
  · exact .inl ((vals gc gx gz).trans (setExt F fun t => iff_of_false (zero t) (W.zero t)))
  have io := fac.1 _ ao _ ia
  have bo : W.r b P.ω := bi.elim (fun lt => fac.1 _ io _ lt) (fun eq => eq.symm ▸ io)
  have rd := (bounds _ _ _ _ _ ia act).2
  have kd := h.1.1.1.1 _ rd _ legal.2.2.2.2.1
  obtain ⟨y,z,w,gy,by',kz,rw⟩ := act
  rw [vals gc gx gy]
  exact .inr ((v y).mpr ⟨b,bo,z,(e z).mpr ⟨k,kd,w,
    (d w).mpr ⟨r,rd,g,bd _ _ _ _ _ rd legal,rw⟩,kz⟩,by'⟩)


/-- One extended table gives a common bound for all members of images
of a fixed set along the original prefix. -/
theorem imageBound {c a d o : M} (h : assumptions W P A)
    (ao : Next W.r a o) (st : InternalEvaluation.Stable W.r P.ω c d a)
    (tab : InternalEvaluation.Table W.r P.ω d o) (X : M) :
    ∃ U, ∀ i Y, Le W.r i a → ImageAt W P c i X Y → setIncl W.r Y U := by
  have F := zf h
  obtain ⟨D,hd⟩ := adjoin F (W.num 0) X
  obtain ⟨K,hk⟩ := (existsProduct W.r F o D).exists
  obtain ⟨B,hb⟩ := (existsProduct W.r F (W.num 1) K).exists
  obtain ⟨A',ha⟩ := (existsProduct W.r F (W.num 3) B).exists
  obtain ⟨_,f,_,hf⟩ := tab A'
  obtain ⟨V,hv⟩ := (existsRange W.r F f).exists
  obtain ⟨U,hu⟩ := (unionSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) V
  refine ⟨U,?_⟩
  intro i Y ia m x xy
  have io := (ao i).mpr ia
  have m' := ((st.1 i ia).2.2 _ m.1.2.2.1).2 X Y |>.mp m
  apply (hu x).mpr
  refine ⟨Y,(hv Y).mpr ⟨W.pair (W.num 2) (W.pair (W.num 0) (W.pair i X)),(hf _ _).mpr ⟨?_,?_⟩⟩,xy⟩
  · refine (ha _).mpr ⟨_,(W.succ 2 _).mpr (.inr rfl),_,?_,W.pairs _ _⟩
    refine (hb _).mpr ⟨_,(W.succ 0 _).mpr (.inr rfl),_,?_,W.pairs _ _⟩
    exact (hk _).mpr ⟨i,io,X,(hd X).mpr (.inl rfl),W.pairs _ _⟩
  exact ⟨_,_,_,_,W.zero,W.succ 0,W.succ 1,
    .inr (.inr ⟨W.pairs _ _,_,i,X,_,.inl io,W.pairs _ _,W.pairs _ _,m'⟩)⟩

/-- A single extension, when one exists, bounds all histories on the
same iteration. In particular this does not require a uniform formula
for the assignment of tables to iterations. -/
theorem historyRange {T L R Γ c a d o : M} (h : assumptions W P A)
    (ao : Next W.r a o) (st : InternalEvaluation.Stable W.r P.ω c d a)
    (tab : InternalEvaluation.Table W.r P.ω d o) :
    ∃ B, ∀ n s q G, Prefix W P T L R Γ n s c a q G → W.r (W.pair q G) B := by
  have F := zf h
  have om := D01_09e1.omega h
  obtain ⟨Q,hq⟩ := imageBound h ao st tab R
  obtain ⟨Y,hy⟩ := imageBound h ao st tab P.γ
  obtain ⟨V,hv⟩ := (finiteSequences W.r F _ om Y).1.exists
  obtain ⟨U,hu⟩ := (finiteSequences W.r F _ om V).1.exists
  obtain ⟨B,hb⟩ := (existsProduct W.r F Q U).exists
  refine ⟨B,?_⟩
  rintro n s q G ⟨no,_,_,fin,_,_,gg,⟨Z,m,qz⟩,hist⟩
  refine (hb _).mpr ⟨q,hq _ _ (.inr rfl) m q qz,G,(hu G).mpr ⟨n,no,gg,?_⟩,W.pairs _ _⟩
  intro i g vg
  obtain ⟨_,j,_,k,_,_,g',_,_,_,_,_,_,_,_,_,_,_,_,pos,vg',_,_,_,_,_,
    ⟨_,_,γ,_,_,mg,sg,_⟩,_,_,⟨_,⟨x,_,_,gx,_⟩,_⟩,_⟩ := hist i ((gg.1.1 i).mpr ⟨_,vg⟩)
  have ja := (fin.2.2.1.1.1 j).mpr ⟨x,gx⟩
  rw [vals gg vg vg']
  exact (hv _).mpr ⟨k,pos.2.2.1,sg.1,fun t y v => hy j γ (.inl ja) mg y (sg.2 t y v)⟩

/-- Bound the domain of the successful steps by collection over the
set of (code, endpoint) pairs. A fiber without extensions needs no table. -/
theorem selectionOfDef {T L R Γ : M} (h : assumptions W P A)
    (ds : Def₂ W.r (Step W P T L R Γ)) :
    Selection W P T L R Γ := by
  have F := zf h
  have om := D01_09e1.omega h
  obtain ⟨C,cc⟩ := iterationRange h
  obtain ⟨I,hi⟩ := (existsProduct W.r F C P.ω).exists
  let covers (i B : M) := ∀ n s c a q G x y, i = W.pair c a →
    x = key W n s c a q G → Step W P T L R Γ x y → W.r (W.pair q G) B
  have dc : Def₂ W.r covers := by
    intro α i j
    unfold covers key
    repeat' first
      | apply D.all | apply D.imp | refine ds _ _ | apply teq | apply tmem
      | apply tpair F | apply tvar
  have tot : ∀ i, W.r i I → ∃ B, covers i B := by
    intro i ii
    obtain ⟨c,_,a,_,e⟩ := (hi i).mp ii
    obtain rfl := (pairExists W.r F c a).unique e (W.pairs _ _)
    by_cases ex : ∃ d o, Next W.r a o ∧ InternalEvaluation.Stable W.r P.ω c d a ∧
        InternalEvaluation.Table W.r P.ω d o
    · obtain ⟨d,o,ao,st,tab⟩ := ex
      obtain ⟨B,hb⟩ := historyRange (T := T) (L := L) (R := R) (Γ := Γ) h ao st tab
      refine ⟨B,?_⟩
      rintro n s c' a' q G x y eq rfl ⟨N,S,C',A',Q,J,_,_,_,_,_,_,ek,_,pr,_⟩
      simp only [key,pairEq] at eq ek
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ek
      exact hb _ _ _ _ pr
    refine ⟨W.num 0,?_⟩
    rintro n s c' a' q G x y eq rfl ⟨N,S,C',A',Q,J,d,o,_,_,_,_,ek,_,_,ao,_,st,_,_,tab,_⟩
    simp only [key,pairEq] at eq ek
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ek
    exact (ex ⟨d,o,ao,st,tab⟩).elim
  obtain ⟨f,gf,sel⟩ := Factor.Tree.select F (zfc h _ (.inl rfl)) I covers dc tot
  obtain ⟨V,hv⟩ := (existsRange W.r F f).exists
  obtain ⟨U,hu⟩ := (unionSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) V
  obtain ⟨X,hx⟩ := (finiteSequences W.r F _ om P.X).1.exists
  obtain ⟨D,hd⟩ := (existsProduct W.r F P.ω U).exists
  obtain ⟨E,he⟩ := (existsProduct W.r F C D).exists
  obtain ⟨J,hj⟩ := (existsProduct W.r F X E).exists
  obtain ⟨B,hb⟩ := (existsProduct W.r F P.ω J).exists
  apply selectBounded (B := B) (zfc h) ds
  intro x y step
  have original := step
  obtain ⟨n,s,c,a,q,G,_,_,_,_,_,_,eq,_,pr,_⟩ := step
  have fin := pr.2.2.2.1
  have cC := cc c a fin pr.2.2.2.2.1
  have ii := (hi _).mpr ⟨c,cC,a,fin.1,W.pairs _ _⟩
  obtain ⟨b,gb⟩ := (gf.1.2 _ ii).exists
  rw [← eq]
  refine (hb _).mpr ⟨n,pr.1,_,?_,W.pairs _ _⟩
  refine (hj _).mpr ⟨s,(hx _).mpr ⟨n,pr.1,pr.2.1⟩,_,?_,W.pairs _ _⟩
  refine (he _).mpr ⟨c,cC,_,?_,W.pairs _ _⟩
  refine (hd _).mpr ⟨a,fin.1,_,?_,W.pairs _ _⟩
  exact (hu _).mpr ⟨b,(hv b).mpr ⟨_,gb⟩,sel _ _ gb n s c a q G x y rfl eq.symm original⟩

section SupplierTrace
open TypeArchive
variable {N : Type u} [Nonempty N] {U : World N} {D : Data N} {j : N ↪ M}

/-- The first coordinates read in the supplier really give the
restriction of the input, including the case k = n. -/
theorem supplierPosition {T L R Γ n s c a q G : M} {Q K V T' : N}
    (J : Inclusion U W j) (ls : listing W P T)
    (pr : Prefix W P T L R Γ n s c a q G)
    (eq : j Q = q) (eo : j D.ω = P.ω)
    (readT : graphValue W.r T n (j T'))
    (ts : Omega.finiteSeq U.r D.ω K T') (inp : inputAt U D Q K V) :
    Position W P T s n (j K) (j V) (j T') := by
  obtain ⟨k,ko,tk,kn,_⟩ := ls.2.2.2 _ _ readT
  have up := seqUp J ts
  rw [eo] at up
  obtain rfl := graphDomain J.outer tk.1 up.1
  have gv := J.graph inp.1.1
  refine ⟨readT,up,ko,kn.symm,gv,graphSub J.outer gv ?_⟩
  intro i ik y vy
  have ni : W.r n P.ω := pr.1
  have fac := omegaOrder W.r J.outer _ pr.2.2.2.1.2.1
  have in' := kn.elim (fun h => h ▸ ik) (fun h => (fac.2 n ni).1 _ h _ ik)
  obtain ⟨_,_,_,_,_,_,_,x,w,_,_,_,_,_,_,_,_,_,_,_,_,sx,qx,_⟩ :=
    pr.2.2.2.2.2.2.2.2 i in'
  obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp ik
  obtain ⟨u,b,qu,vu⟩ := inp.2 i hi
  have val := (J.gv _ _ _).mpr qu
  rw [eq,J.pair] at val
  rw [vals gv vy ((J.gv _ _ _).mpr vu),(W.pair_injective (vals pr.2.2.2.2.2.1 val qx)).1]
  exact sx

theorem cutUp (J : Inclusion U W j) {t k v : N} (ct : cut U.r t k v) :
    cut W.r (j t) (j k) (j v) := by
  refine ⟨J.graph ct.1,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hz
  exact (J.mem _ _).mpr (ct.2 x hx)

theorem packedEntryUp (J : Inclusion U W j) {q i x l τ d : N}
    (entry : graphValue U.r q i (U.pair x (Internal.pack U l τ d))) :
    graphValue W.r (j q) (j i) (W.pair (j x) (Internal.pack W (j l) (j τ) (j d))) := by
  simpa only [Internal.pack,J.pair] using (J.gv _ _ _).mpr entry

end SupplierTrace

/-- The unary top relation has the entire support as its image. -/
theorem supportBelow (F : modelsZF W.r) {δ : M} {e : Over W}
    (ge : inV W e.E.graph δ) (se : ExactStrength W e e.B.support) :
    W.r e.B.support δ := by
  obtain ⟨X,_,allX⟩ := e.E.laws.top 1
  obtain ⟨a,d,_,hd,p,hp,c,hc,t,ht,ep⟩ := e.E.codes.1 X
  have eq : d = e.B.support := by
    apply setExt F
    intro x
    rw [← e.ambient]
    exact ⟨hd.1 x,fun hx => (hd.2 ⟨x,hx⟩).mpr ((allX (fun _ => ⟨x,hx⟩)).mp trivial)⟩
  have pt := (ep t).mpr (.inr rfl)
  have td := (ht d).mpr (.inr rfl)
  rw [e.ambient] at hp pt td
  rw [eq] at td
  exact ordLt F se.1 (down F (down F (down F ge hp) pt) td)

def projection (W : World M) (P : Data M) (c a : M) : Carrier W P c a ↪ M :=
  ⟨Subtype.val,Subtype.val_injective⟩

set_option maxHeartbeats 1200000 in
/-- Once the construction and its parameters have been transported to the
supplier, recover the request, the earlier response and a single extender
beating all old supports. The length is recovered from tree membership. -/
theorem positiveSupply {T L R Γ n s c a q G : M}
    (h : assumptions W P A) (ls : listing W P T)
    (pr : Prefix W P T L R Γ n s c a q G) (nz : n ≠ W.num 0)
    [Nonempty (Carrier W P c a)]
    {U : World (Carrier W P c a)} {D : Data (Carrier W P c a)}
    {H : {B // Hierarchy U B}} {A' T' L' L₁ R' Γ' Q : Carrier W P c a}
    (J : TypeArchive.Inclusion U W (projection W P c a))
    (hu : assumptions U D A') (dh : Defined U H)
    (hc : construction U D H T' L' L₁ R' Γ')
    (eq : Q.val = q) (qr : U.r Q R') (et : T'.val = T)
    (eo : D.ω.val = P.ω) (ed : D.δ.val = P.δ) (eth : D.θ.val = P.θ)
    (mg : ImageAt W P c a Γ Γ'.val) :
    ∃ k v t l m κ y r j x τ d p i w : Carrier W P c a,
      Position W P T s n k.val v.val t.val ∧
      request U D H k v t l m κ y r ∧ insertBeforeLast U k l m p ∧
      Asked W P c a Γ q k.val (Internal.pack U m κ y).val κ.val r.val ∧
      W.r j.val n ∧ graphValue W.r T j.val w.val ∧ cut W.r t.val i.val w.val ∧
      Next W.r i.val k.val ∧
      graphValue W.r q j.val (W.pair x.val (Internal.pack W l.val τ.val d.val)) ∧
      W.r P.θ τ.val ∧
      Comparison W P c a k.val (Internal.pack U m κ y).val
        (Internal.pack W l.val τ.val d.val) p.val ∧
      admissible U D l τ d ∧ U.r τ κ ∧ Internal.Elastic U l d ∧
      ∃ e : Over U, inV U e.E.graph D.δ ∧ inV W e.E.graph.val P.δ ∧
        e.B.κ = τ ∧ W.r e.B.support.val P.δ ∧
        (∀ b u f ρ g, W.r b a → Active W.r c b u f ρ g → W.r ρ e.B.support.val) ∧
        aboveOmega U κ e.B.support ∧ aboveOmega W κ.val e.B.support.val ∧
        Inacc U e.B.support ∧ ExactStrength U e e.B.support ∧
        ∃ K B, Image U e τ K ∧ Image U e d B ∧ Internal.Lower U l m p κ y K B ∧
          ∃ lab, Internal.labels U l lab ∧ InternalOneStep.Changed.{u,u} U e τ d K B κ
            (InternalRecordTests.lowerCode U l m p κ y lab) := by
  let π := projection W P c a
  have mem (x y : Carrier W P c a) : W.r x.val y.val ↔ U.r x y := J.mem x y
  have gv (x y z : Carrier W P c a) : graphValue W.r x.val y.val z.val ↔ graphValue U.r x y z := J.gv x y z
  obtain ⟨_,_,tr,_⟩ := id hc
  obtain ⟨I,io,gq,_⟩ := tr.1 Q qr
  have gq' : graphOn W.r Q.val I.val := J.graph gq
  rw [eq] at gq'
  have ei := graphDomain J.outer gq' pr.2.2.2.2.2.1
  have ne : I ≠ U.num 0 := fun e => nz (ei.symm.trans
    ((congrArg π e).trans (InternalRecordTests.num J 0)))
  obtain ⟨z,zd,bd⟩ := previousBound h pr.2.2.2.1 pr.2.2.2.2.1
  rw [← ed] at zd
  obtain ⟨Z,hz,rfl⟩ := (J.members D.δ z).mp zd
  obtain ⟨k,v,t,l,m,κ,y,r,j,x,τ,d,p,gt,ts,inp,gu,req,_,ji,entry,
      ⟨i,w,ik,ct,gw⟩,ins,exc,ad,el,e,ge,ce,be,⟨b,db,kb,bs⟩,ie,se,rest⟩ :=
    supplierChoice hu hc io ne qr gq Z hz
  have pos := supplierPosition J ls pr eq eo (T' := t) (by
    rw [← et,← ei]; exact (gv _ _ _).mpr gt) ts inp
  have ak := requestAdmissible (zf hu) req
  have rel : ∀ x y, U.r x y ↔ W.r x.val y.val := fun x y => (mem x y).symm
  refine ⟨k,v,t,l,m,κ,y,r,j,x,τ,d,p,i,w,pos,req,ins,?_,?_,?_,cutUp J ct,
    (InternalRecordTests.succ J _ _).mp ik,?_,?_,?_,ad,exc.1,el,e,ge,?_,ce,?_,?_,⟨b,db,kb,bs⟩,
    ⟨_,(InternalRecordTests.domain J _).mp db,(mem _ _).mpr kb,(mem _ _).mpr bs⟩,ie,se,rest⟩
  · refine ⟨U,inferInstance,rel,H,dh,Γ',Q,k,l,m,y,κ,r,mg,eq,rfl,req.1,req.2.1,rfl,gu,
      rfl,req.2.2.2.1,rfl,req.2.2.2.2.1,ak.2.1,?_,?_⟩
    · rw [← eth]; exact (mem _ _).mpr ak.2.2.1
    rw [← ed]; exact (mem _ _).mpr ak.2.2.2
  · rw [← ei]; exact (mem _ _).mpr ji
  · rw [← et]; exact (gv _ _ _).mpr gw
  · rw [← eq]; exact packedEntryUp J entry
  · rw [← eth]; exact (mem _ _).mpr ad.2.2.1
  · refine ⟨U,inferInstance,rel,H,dh,D.δ,k,l,m,y,κ,τ,d,p,ed,rfl,rfl,req.1,req.2.1,
      ins,rfl,?_,el,exc⟩
    change π (Internal.pack U l τ d) = Internal.pack W (π l) (π τ) (π d)
    simp only [π,Internal.pack,J.pair]
  · rw [← ed]; exact (InternalRecordTests.rank J _ _).mp ge
  · rw [← ed]; exact (mem _ _).mpr (supportBelow (zf hu) ge se)
  intro i u f ρ g ia act
  have lt := (mem _ _).mpr be
  rcases bd _ _ _ _ _ ia act with lo|lo
  · exact (ord ((InternalRecordTests.ordinal J _).mp se.1)).1 _ lt _ lo
  rw [lo]; exact lt


section Target
open TypeArchive InternalRecordTests
variable {N B : Type u} [Nonempty N] [Nonempty B] {U : World N} {V : World B}
  {j : N ↪ M} {e : B ↪ M}

theorem seqBack (J : Inclusion U W j) {k X s : N}
    (seq : Omega.finiteSeq W.r (j X) (j k) (j s)) : Omega.finiteSeq U.r X k s :=
  ⟨InternalLiftTests.graphBack J seq.1,
    fun _ _ g => (J.mem _ _).mp (seq.2 _ _ ((J.gv _ _ _).mpr g))⟩

theorem insertionAbsolute (J : Inclusion U W j) {k l m p : N} :
    insertBeforeLast U k l m p ↔ insertBeforeLast W (j k) (j l) (j m) (j p) := by
  unfold insertBeforeLast
  rw [inj J,get J p k l]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h i hi
    obtain ⟨i,ik,rfl⟩ := (J.members _ _).mp hi
    exact (get J _ _ _).mp (h i ik)
  exact fun h i hi => (get J _ _ _).mpr (h _ ((J.mem _ _).mpr hi))

/-- Reading the actual lower-test member in a transitive target recovers
all the request fields, even when the whole supplier record is absent. -/
theorem readLowerMember (J : Inclusion U W j) {l m p κ b lab : M} {d : N}
    (mem : W.r (lowerCode W l m p κ b lab) (j d)) :
    ∃ m' p' κ' b' : N, j m' = m ∧ j p' = p ∧ j κ' = κ ∧ j b' = b := by
  obtain ⟨z,_,eq⟩ := (J.members _ _).mp mem
  obtain ⟨_,z,_,_,hz⟩ := unpair J eq
  obtain ⟨_,z,_,_,hz⟩ := unpair J hz
  obtain ⟨m',z,_,hm,hz⟩ := unpair J hz
  obtain ⟨p',z,_,hp,hz⟩ := unpair J hz
  obtain ⟨z,_,_,hz,_⟩ := unpair J hz
  obtain ⟨_,z,_,_,hz⟩ := unpair J hz
  obtain ⟨κ',z,_,hk,hz⟩ := unpair J hz
  obtain ⟨_,b',_,_,hb⟩ := unpair J hz
  exact ⟨m',p',κ',b',hm,hp,hk,hb⟩

/-- Only the transported inequalities and the single labelled lower
test are required from the comparison of the ultrapowers. -/
theorem lowerInTarget (J : Inclusion U W j) (E : Inclusion V W e)
    {k l m p κ b lab : N} {k' l' τ d : B}
    (ek : j k = e k') (el : j l = e l')
    (ip : insertBeforeLast U k l m p) (hl : Internal.labels U l lab)
    (lt : W.r (j κ) (e τ)) (mem : W.r (j (lowerCode U l m p κ b lab)) (e d)) :
    ∃ m' p' κ' b' : B, j m = e m' ∧ j p = e p' ∧ j κ = e κ' ∧ j b = e b' ∧
      insertBeforeLast V k' l' m' p' ∧ Internal.Lower V l' m' p' κ' b' τ d := by
  have test : W.r (lowerCode W (j l) (j m) (j p) (j κ) (j b) (j lab)) (e d) := by
    simpa only [lowerCode,Internal.pack,J.pair,num J] using mem
  obtain ⟨m',p',κ',b',em,ep,ec,eb⟩ := readLowerMember E test
  have ins := (insertionAbsolute J).mp ip
  refine ⟨m',p',κ',b',em.symm,ep.symm,ec.symm,eb.symm,?_,?_⟩
  · apply (insertionAbsolute E).mpr
    rwa [← ek,← el,em,ep]
  apply (lowerTest E _ _ _ _ _ _ _).mpr
  rw [← el,em,ep,ec,eb]
  exact ⟨lt,ins.1,j lab,(labs J _ _).mp hl,test⟩

end Target

/-- The domain length needed for a finite word lies strictly below the
cardinality of the powerset of ω. -/
theorem wordLength {k δ : M} (h : assumptions W P A) (ko : W.r k P.ω)
    (dom : TypeRecords.Domain W δ) : D01_09b1.Internal.Length W.r k := by
  have F := zf h
  have om := D01_09e1.omega h
  obtain ⟨o,oo,od⟩ := dom.2.1
  have ok := ordMember (ordMember (ord dom.1) od) (om.2 _ ((UP.omegaReal _).mp oo).1 _ ko)
  obtain ⟨B,hb⟩ := (powerSetSemantics W.r).mp (F _ ((memZF _).mpr (by simp))) P.ω
  obtain ⟨d,⟨hd,_⟩,_⟩ := cardinalExists W.r F (zfc h _ (.inl rfl)) B
  refine ⟨ok,P.ω,B,d,om,hb,hd,?_⟩
  rcases (ordinalComparison W.r F k d ok hd.1).1 with lt|eq|gt
  · exact .inr lt
  · exact .inl eq
  have dw := (omegaOrder W.r F _ om).1 _ ko _ gt
  exact ((cantorPower W.r F P.ω B hb).2.1 (injectionTrans F (sizeInjections F hd.2.1).1
    (inclusionInjection F ((omegaOrder W.r F _ om).1 _ dw)))).elim

/-- Bring a finite sequence into an iterate using closure on the actual
index set. This also handles externally nonstandard lengths. -/
theorem wordInStage {c o δ : M} [Nonempty (Carrier W P c o)]
    {V : World (Carrier W P c o)} (E : TypeArchive.Inclusion V W (projection W P c o))
    (h : assumptions W P A) (dom : TypeRecords.Domain W δ)
    (cl : InternalStages.Closed W.r (InternalIteration.Domain W.r P.ω c o))
    {k X : Carrier W P c o} {v : M} (ko : W.r k.val P.ω)
    (seq : Omega.finiteSeq W.r X.val k.val v) :
    ∃ v' : Carrier W P c o, v'.val = v ∧ Omega.finiteSeq V.r X k v' := by
  have hv : InternalIteration.Domain W.r P.ω c o v := by
    apply cl _ (wordLength h ko dom) v seq.1
    intro i y val
    obtain ⟨z,_,rfl⟩ := (E.members X y).mp (seq.2 i y val)
    exact z.property
  exact ⟨⟨v,hv⟩,rfl,seqBack E seq⟩

section Completion
open TypeArchive InternalRecordTests
variable {N : Type u} [Nonempty N] {U : World N} {D : Data N} {A₀ : N}
  {H : {C // Hierarchy U C}} {j : N ↪ M}
  {c o L : M} [Nonempty (Carrier W P c o)] {V : World (Carrier W P c o)}
  {Q : Data (Carrier W P c o)} {A₁ : Carrier W P c o}
  {G : {C // Hierarchy V C}}

set_option maxHeartbeats 1600000 in
/-- Finish the labelled insertion in the new odd model. Only the old
tuple and the two membership facts about its record must be transported
by the new edge. The request and its syntax are recovered locally. -/
theorem completeInsertion
    (hw : assumptions W P A) (hu : assumptions U D A₀) (hv : assumptions V Q A₁)
    (J : Inclusion U W j) (E : Inclusion V W (projection W P c o))
    (dg : Defined V G) (cl : InternalStages.Closed W.r (InternalIteration.Domain W.r P.ω c o))
    (jx : j D.X = P.X) (jo : j D.ω = P.ω) (jy : j D.Y = P.Y) (jd : j D.δ = P.δ)
    (ex : Q.X.val = P.X) (eo : Q.ω.val = P.ω) (ey : Q.Y.val = P.Y) (ed : Q.δ.val = P.δ)
    (ms : ImageAt W P c o P.S Q.S.val) (mg : ImageAt W P c o P.γ Q.γ.val)
    {k v t l m κ b r p lab : N}
    (req : request U D H k v t l m κ b r) (ip : insertBeforeLast U k l m p)
    (hl : Internal.labels U l lab)
    {h k' l' τ d B η x f : Carrier W P c o}
    (ek : j k = k'.val) (hk : Internal.Succ V h k') (kl : Internal.Succ V k' l')
    (ml : ImageAt W P c o L B.val)
    (old : Internal.Realizes V G.val η Q.δ l' x τ d)
    (lt : W.r (j κ) τ.val) (mem : W.r (j (lowerCode U l m p κ b lab)) d.val)
    (hd : Internal.Get V x (V.num 0) Q.S) (last : Internal.Get V x k' B)
    (gf : graphOn V.r f h)
    (entries : ∀ i, V.r i h → ∃ z y, Internal.Succ V i z ∧ V.r z k' ∧
      graphValue V.r f i y ∧ Internal.Get V x z (V.pair i y)) :
    ∃ g, Section W P c o (j k) (j v) (j t) g ∧ cut W.r g h.val f.val ∧
      Realization W P c o L (j k) g (j (Internal.pack U m κ b)) false ∧
      Inserted W P c o (j k) (j (Internal.pack U m κ b))
        (Internal.pack V l' τ d).val (j p) ∧ ∃ z, graphValue W.r g h.val z := by
  let e := projection W P c o
  have matchSucc {z z' : N} {a a' : Carrier W P c o}
      (eq : j z = e a) (su : Internal.Succ U z z') (sv : Internal.Succ V a a') :
      j z' = e a' := by
    have su' := (InternalRecordTests.succ J _ _).mp su
    rw [eq] at su'
    exact succEq J.outer su' ((InternalRecordTests.succ E _ _).mp sv)
  have el := matchSucc ek req.1 kl
  obtain ⟨m',p',κ',b',em,ep,ec,eb,ins,low⟩ := lowerInTarget J E ek el ip hl lt mem
  have lm : Internal.Succ V l' m' := by
    apply (InternalRecordTests.succ E _ _).mpr
    rw [← el,← em]
    exact (InternalRecordTests.succ J _ _).mp req.2.1
  have pack : (Internal.pack V m' κ' b').val = j (Internal.pack U m κ b) := by
    change projection W P c o _ = _
    simp only [Internal.pack,E.pair,J.pair,em,ec,eb]
  obtain ⟨ko,_,_,_,sq,_⟩ := req.2.2.1.2
  have kv : W.r k'.val P.ω := by rw [← ek,← jo,J.mem]; exact ko
  have dom := (InternalRecordTests.domain E _).mp old.1
  have s1 := seqUp J sq.1
  have s2 := seqUp J sq.2.1
  rw [jx,← ex,ek] at s1
  rw [jo,← eo,ek] at s2
  obtain ⟨v',ev,sv⟩ := wordInStage E hw dom cl kv s1
  obtain ⟨t',et,st⟩ := wordInStage E hw dom cl kv s2
  obtain ⟨ν,z,g,q,_,su,rz,gl,gs,sg,sy,ng,cf,⟨y,gy,_⟩,slots⟩ :=
    realizeAcross hu hv (zfc hw) J E jx jo jy ex eo ey (jd.trans ed.symm) ek ev.symm et.symm
      el em ec eb sv st req hk ins old low hd last gf entries
  have rel : ∀ a b, V.r a b ↔ W.r a.val b.val := fun a b => (E.mem a b).symm
  refine ⟨g.val,?_,cutUp E cf,?_,?_,y.val,(E.gv _ _ _).mpr gy⟩
  · rw [ek,← ev,← et]
    exact ⟨g.property,Q.S.val,Q.γ.val,q.val,ms,mg,seqUp E sg,
      syncUp E ex eo ey sy,nodeUp E ng⟩
  · refine ⟨V,inferInstance,rel,G,dg,Q.S,B,Q.δ,k',l',m',z,ν,κ',b',ms,ml,ed,ek.symm,
      pack,kl,lm,su,rz,gs,gl,?_⟩
    intro i hi
    obtain ⟨a,b,ia,al,gb,ab⟩ := slots i hi
    exact ⟨a,b,ia,al,(E.gv _ _ _).mpr gb,ab⟩
  exact ⟨V,inferInstance,rel,G,dg,k',l',m',b',κ',τ,d,p',ek.symm,ep.symm,kl,lm,ins,
    pack,rfl,low⟩
end Completion

section Preserve
variable {c d a i : M}

omit [Nonempty M] in
theorem comparisonStable {k u w p : M} (st : InternalEvaluation.Stable W.r P.ω c d a)
    (hi : Le W.r i a) (cmp : Comparison W P c i k u w p) :
    Comparison W P d i k u w p := by
  have eq := funext fun x => propext ((st.1 i hi).1 x)
  unfold Comparison AtStage Carrier at *
  rw [← eq]
  exact cmp

omit [Nonempty M] in
theorem imageStable {x y : M} (st : InternalEvaluation.Stable W.r P.ω c d a)
    (hi : Le W.r i a) (im : ImageAt W P c i x y) : ImageAt W P d i x y :=
  ((st.1 i hi).2.2 _ im.1.2.2.1).2 _ _ |>.mp im

omit [Nonempty M] in
theorem sectionStable {k v t g : M} (st : InternalEvaluation.Stable W.r P.ω c d a)
    (hi : Le W.r i a) (sec : Section W P c i k v t g) : Section W P d i k v t g := by
  obtain ⟨hg,S,γ,q,mS,mγ,rest⟩ := sec
  exact ⟨((st.1 i hi).1 _).mp hg,S,γ,q,imageStable st hi mS,imageStable st hi mγ,rest⟩

omit [Nonempty M] in
theorem realizationStable {L k g w : M} {answer : Bool}
    (st : InternalEvaluation.Stable W.r P.ω c d a)
    (hi : Le W.r i a) (real : Realization W P c i L k g w answer) :
    Realization W P d i L k g w answer := by
  have eq := funext fun x => propext ((st.1 i hi).1 x)
  unfold Realization AtStage Carrier at real ⊢
  rw [← eq]
  obtain ⟨U,ne,rel,H,dh,S,B,δ,K,l,m,x,η,τ,b,ms,mb,rest⟩ := real
  exact ⟨U,ne,rel,H,dh,S,B,δ,K,l,m,x,η,τ,b,imageStable st hi ms,imageStable st hi mb,rest⟩
end Preserve

namespace Transport
open PreExtender
variable {α : Type}

def formulaAt (W : World M) (φ : TupleForm 3) (x y z : M) : Prop :=
  letI : Nonempty M := ⟨x⟩
  Core.satisfies W.r φ ![x,y,z]

/-- The hierarchy equations for the actual formula defining the stages.
The two row tests are imposed only on correctly shaped arguments. -/
def Describes (W : World M) (φ : TupleForm 3) :=
  ∀ η, IsOrdinal W.r η → ∃ L D g,
    (∀ l d, formulaAt W φ η l d ↔ l = L ∧ d = D) ∧
    graphOn W.r g η ∧
    (∀ ν, W.r ν η → ∃ l d, formulaAt W φ ν l d ∧ Uniform.At W g ν l d) ∧
    (∀ i j p c δ x r, r = W.pair i (W.pair j (W.pair p (W.pair c (W.pair δ x)))) →
      (W.r r L ↔ Uniform.RowL W η g r)) ∧
    ∀ i δ κ x r, r = W.pair i (W.pair δ (W.pair κ x)) →
      (W.r r D ↔ Uniform.RowD W η g r)

theorem uFormula (φ : TupleForm 3) (i x y : α) :
    Uniform.U.{u} (fun W s => formulaAt W φ (s i) (s x) (s y)) := by
  have h : Uniform.U.{u} (α := Fin 3) (fun W s => letI := Nonempty.intro (s 0); Core.satisfies W.r φ s) :=
    ⟨φ,fun _ _ _ => Iff.rfl⟩
  apply (h.sub ![i,x,y]).congr
  intro M _ W _ s
  unfold formulaAt
  apply iff_of_eq
  congr 1
  funext r
  fin_cases r <;> rfl

set_option maxHeartbeats 1200000 in
theorem uDescribes (φ : TupleForm 3) :
    Uniform.U.{u} (α := Fin 0) (fun W _ => Describes W φ) := by
  unfold Describes
  repeat' first
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.ord _
    | refine uFormula φ _ _ _
    | refine Uniform.graph _ _
    | refine Uniform.uAt _ _ _ _
    | refine Uniform.uRowL Uniform.movesDef _ _ _
    | refine Uniform.uRowD Uniform.movesDef _ _ _
    | refine Uniform.teq ?_ ?_
    | refine Uniform.var _
    | apply Uniform.tpair
    | apply Uniform.U.all
    | apply Uniform.U.ex
    | apply Uniform.U.and
    | apply Uniform.U.imp
    | apply Uniform.U.iff

def ByFormula (W : World M) (φ : TupleForm 3) (H : M → Stage M) :=
  ∀ η, IsOrdinal W.r η → ∀ l d, Core.satisfies W.r φ ![η,l,d] ↔
    l = (H η).lower ∧ d = (H η).elastic

theorem describes {H : {B // Hierarchy W B}} {φ : TupleForm 3}
    (F : modelsZF W.r) (defn : ByFormula W φ H.val) : Describes W φ := by
  intro η o
  obtain ⟨g,hg,ag⟩ := Copy.historyGraph F (H := H) ⟨φ,defn⟩ o
  refine ⟨_,_,g,defn η o,hg,?_,?_,?_⟩
  · intro ν lt
    have vo := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (ord o) lt)
    exact ⟨_,_,(defn ν vo _ _).mpr ⟨rfl,rfl⟩,_,ag ν lt,rfl⟩
  · rintro i j p c δ x _ rfl
    rw [Copy.rowL,Uniform.lowerAt_iff hg ag]
    exact (H.property η o).1 i j p c δ x
  rintro i δ κ x _ rfl
  rw [Copy.rowD,Uniform.elasticAt_iff hg ag]
  exact (H.property η o).2 i δ κ x

theorem interpret {φ : TupleForm 3} (h : Describes W φ) :
    ∃ H : {B // Hierarchy W B}, ByFormula W φ H.val := by
  classical
  have vals (η) : ∃ s : Stage M, IsOrdinal W.r η →
      ∀ l d, Core.satisfies W.r φ ![η,l,d] ↔ l = s.lower ∧ d = s.elastic := by
    by_cases o : IsOrdinal W.r η
    · obtain ⟨L,D,_,eq,_⟩ := h η o
      exact ⟨⟨L,D⟩,fun _ => eq⟩
    exact ⟨⟨η,η⟩,fun ho => (o ho).elim⟩
  choose H defn using vals
  refine ⟨⟨H,?_⟩,defn⟩
  intro η o
  obtain ⟨L,D,g,eq,hg,ag,rl,rd⟩ := h η o
  obtain ⟨rfl,rfl⟩ := (defn η o L D).mp ((eq _ _).mpr ⟨rfl,rfl⟩)
  have hist (ν) (lt : W.r ν η) :
      graphValue W.r g ν (W.pair (H ν).lower (H ν).elastic) := by
    obtain ⟨l,d,a,_,gv,rfl⟩ := ag ν lt
    have vo := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr (ordMember (ord o) lt)
    obtain ⟨rfl,rfl⟩ := (defn ν vo l d).mp a
    exact gv
  constructor
  · intro i j p c δ x
    rw [← Uniform.lowerAt_iff hg hist,← Copy.rowL]
    exact rl i j p c δ x _ rfl
  intro i δ κ x
  rw [← Uniform.elasticAt_iff hg hist,← Copy.rowD]
  exact rd i δ κ x _ rfl
end Transport

namespace Transport
variable {N : Type u} [Nonempty N] {V : World N} {f : M → N}

theorem transfer (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f)
    {n : ℕ} {R : Uniform.Family.{u} (Fin n)} (d : Uniform.U R) (s : Fin n → M) :
    R W s ↔ R V (f ∘ s) := by
  obtain ⟨p,hp⟩ := d
  exact (hp W zw s).symm.trans ((el p s).trans (hp V zv _))

theorem hierarchy (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f)
    {H : {B // Hierarchy W B}} (dh : Defined W H) :
    ∃ G : {B // Hierarchy V B}, Defined V G ∧
      ∀ η δ n x κ b, Internal.Realizes W H.val η δ n x κ b →
        Internal.Realizes V G.val (f η) (f δ) (f n) (f x) (f κ) (f b) := by
  obtain ⟨φ,hφ⟩ := dh
  have desc := (transfer zw zv el (uDescribes φ) Fin.elim0).mp
    (describes (H := H) (fun _ h => zw _ (.inr h)) hφ)
  obtain ⟨G,hg⟩ := interpret desc
  refine ⟨G,⟨φ,hg⟩,?_⟩
  intro η δ n x κ b real
  have o := real.2.2.1.1
  have o' := (transfer zw zv el (Uniform.ord (0 : Fin 1)) ![η]).mp o
  have hl := (el φ ![η,(H.val η).lower,(H.val η).elastic]).mp
    ((hφ η o _ _).mpr ⟨rfl,rfl⟩)
  have hs : G.val (f η) = ⟨f (H.val η).lower,f (H.val η).elastic⟩ := by
    rw [show f ∘ ![η,(H.val η).lower,(H.val η).elastic] =
        ![f η,f (H.val η).lower,f (H.val η).elastic] by funext i; fin_cases i <;> rfl] at hl
    obtain ⟨a,b⟩ := (hg _ o' _ _).mp hl
    rw [a,b]
    rfl
  apply (Uniform.real_iff hs).mp
  exact (transfer zw zv el (Uniform.uReal (0 : Fin 8) 1 2 3 4 5 6 7)
    ![(H.val η).lower,(H.val η).elastic,η,δ,n,x,κ,b]).mp
    ((Uniform.real_iff (A := H.val) (η := η) (L := (H.val η).lower)
      (D := (H.val η).elastic) rfl).mpr real)

/-- Quantification over the middle slots is internal. This is important
when the embedding is not surjective on the model's natural numbers. -/
def Slots (W : World M) (h k l x S B g : M) :=
  Internal.Succ W h k ∧ Internal.Succ W k l ∧
  Internal.Get W x (W.num 0) S ∧ Internal.Get W x k B ∧ graphOn W.r g h ∧
  ∀ i, W.r i h → ∃ z y, Internal.Succ W i z ∧ W.r z k ∧
    graphValue W.r g i y ∧ Internal.Get W x z (W.pair i y)

theorem uSlots {α : Type} (h k l x S B g : α) :
    Uniform.U.{u} (fun W s => Slots W (s h) (s k) (s l) (s x) (s S) (s B) (s g)) := by
  have head : Uniform.U.{u} (fun W s => Internal.Get W (s x) (W.num 0) (s S)) := by
    have u : Uniform.U.{u} (fun W s => ∃ i, i = W.num 0 ∧ Internal.Get W (s x) i (s S)) := by
      apply Uniform.U.ex
      exact (Uniform.teq (Uniform.var none) (Uniform.numeral 0)).and
        (Uniform.get (some x) none (some S))
    exact u.congr fun _ _ _ => by simp
  have slot {β : Type} (a b i y : β) :
      Uniform.U.{u} (fun W s => Internal.Get W (s a) (s b) (W.pair (s i) (s y))) := by
    have u : Uniform.U.{u} (fun W s => ∃ z, z = W.pair (s i) (s y) ∧ Internal.Get W (s a) (s b) z) := by
      apply Uniform.U.ex
      exact (Uniform.pair (some i) (some y) none).and (Uniform.get (some a) (some b) none)
    exact u.congr fun _ _ _ => by simp
  unfold Slots Internal.Succ
  repeat' first
    | exact head
    | refine slot _ _ _ _
    | refine Uniform.get _ _ _
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.gv _ _ _
    | refine Uniform.graph _ _
    | apply Uniform.U.all
    | apply Uniform.U.ex
    | apply Uniform.U.and
    | apply Uniform.U.or
    | apply Uniform.U.iff
    | apply Uniform.U.imp

theorem slots (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f) {h k l x S B g : M}
    (s : Slots W h k l x S B g) : Slots V (f h) (f k) (f l) (f x) (f S) (f B) (f g) :=
  (transfer zw zv el (uSlots (0 : Fin 7) 1 2 3 4 5 6) ![h,k,l,x,S,B,g]).mp s
end Transport

section Views
variable {c a : M} [Nonempty (Carrier W P c a)] {U : World (Carrier W P c a)}

theorem stageModel (F : modelsZF W.r)
    (model : SetTheory.transitiveModel W.r (InternalIteration.Domain W.r P.ω c a) Core.ZFC)
    (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) :
    SetTheory.models U.r Core.ZFC ∧ TypeArchive.Inclusion U W (projection W P c a) := by
  have z : SetTheory.models U.r Core.ZFC := by
    rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rel x y)]
    exact model.2.2
  refine ⟨z,fun _ h => z _ (.inr h),F,?_⟩
  intro x y
  constructor
  · intro yx
    exact ⟨⟨y,model.2.1 y _ yx x.property⟩,(rel _ _).mpr yx,rfl⟩
  rintro ⟨w,wx,rfl⟩
  exact (rel w x).mp wx

end Views

namespace Transport

theorem pair {N : Type u} [Nonempty N] {V : World N} {f : M → N}
    (zw : SetTheory.models W.r Core.ZFC) (zv : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r f) (x y : M) :
    f (W.pair x y) = V.pair (f x) (f y) :=
  (transfer zw zv el (Uniform.pair (0 : Fin 3) 1 2) ![x,y,W.pair x y]).mp rfl

theorem parent {b o c h g L m τ d : M}
    [Nonempty (Carrier W P c o)] {V : World (Carrier W P c o)}
    (F : modelsZF W.r)
    (model : SetTheory.transitiveModel W.r (InternalIteration.Domain W.r P.ω c b) Core.ZFC)
    (zv : SetTheory.models V.r Core.ZFC) (relV : ∀ x y, V.r x y ↔ W.r x.val y.val)
    (elem : InternalStages.Elementary W.r P.ω c b o)
    (dg : InternalIteration.Domain W.r P.ω c b g)
    (gg : graphOn W.r g h)
    (real : Realization W P c b L h g (Internal.pack W m τ d) true) :
    ∃ (G : {C // Hierarchy V C}) (S B δ h' k l x η K D f : Carrier W P c o),
      Defined V G ∧ Internal.Realizes V G.val η δ l x K D ∧ Slots V h' k l x S B f ∧
      Map W.r P.ω c b o g f.val ∧ Map W.r P.ω c b o h h'.val ∧
      Map W.r P.ω c b o P.δ δ.val ∧ Map W.r P.ω c b o τ K.val ∧
      Map W.r P.ω c b o d D.val ∧
      Map W.r P.ω c b o (Internal.pack W m τ d) (Internal.pack V l K D).val ∧
      (∃ Y, ImageAt W P c b P.S Y ∧ Map W.r P.ω c b o Y S.val) ∧
      ∃ Y, ImageAt W P c b L Y ∧ Map W.r P.ω c b o Y B.val := by
  obtain ⟨U,ne,rel,H,dh,S,B,δ,i,k,l,x,η,K,D,ms,mb,ed,ei,pack,ik,kl,_,rx,hd,last,entries⟩ := real
  obtain ⟨zu,J⟩ := stageModel F model rel
  obtain ⟨_,_,j,maps,el⟩ := elem
  have ej : SetTheory.elementary U.r V.r j := by
    rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rel x y),
        show V.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (relV x y)]
    exact el
  obtain ⟨G,dG,tr⟩ := hierarchy zu zv ej dh
  let f : Carrier W P c b := ⟨g,dg⟩
  have gf : graphOn U.r f i := by
    apply InternalLiftTests.graphBack J
    change graphOn W.r g i.val
    rwa [ei]
  have s : Slots U i k l x S B f := by
    refine ⟨ik,kl,hd,last,gf,?_⟩
    intro a ai
    obtain ⟨z,y,az,zk,gy,zy⟩ := entries a ai
    exact ⟨z,y,az,zk,(J.gv f _ _).mp gy,zy⟩
  have field : Internal.pack W l.val K.val D.val = Internal.pack W m τ d := by
    change projection W P c b (Internal.pack U l K D) = _ at pack
    simp only [Internal.pack,J.pair] at pack
    exact pack
  have eq := W.pair_injective field
  have mv (a) := (maps a (j a)).mpr rfl
  have mp := mv (Internal.pack U l K D)
  rw [pack] at mp
  simp only [Internal.pack,pair zu zv ej] at mp
  refine ⟨G,j S,j B,j δ,j i,j k,j l,j x,j η,j K,j D,j f,dG,tr _ _ _ _ _ _ rx,
    slots zu zv ej s,mv f,?_,?_,?_,?_,mp,⟨_,ms,mv S⟩,⟨_,mb,mv B⟩⟩
  · rw [← ei]; exact mv i
  · rw [← ed]; exact mv δ
  · rw [← eq.1]; exact mv K
  rw [← (W.pair_injective eq.2).2]; exact mv D
end Transport

theorem rankInside (F : modelsZF W.r) {x κ : M} (v : inV W x κ) :
    ∃ a, InternalFixation.AtRank W.r x a ∧ W.r a κ := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 κ (ord v.1)).exists
  obtain ⟨a,ha⟩ := (V.1.1 x).exists
  exact ⟨a,⟨_,V.1,fun i j => drel r i j,ha⟩,
    ((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ ha).mp ((inVIff F V hK x).mp v)⟩

omit [Nonempty M] in
theorem mapDomain {c i j x y : M} (m : Map W.r P.ω c i j x y) :
    InternalIteration.Domain W.r P.ω c i x ∧ InternalIteration.Domain W.r P.ω c j y := by
  obtain ⟨_,_,_,_,_,sx,ty,dom,_⟩ := m
  exact ⟨dom _ _ sx,dom _ _ ty⟩

theorem edgeLengthFixed {c a b o τ ρ f h y : M} (hyp : assumptions W P A)
    (fix : InternalFixation.Result W.r P.ω c o P.δ P.θ)
    (ev : InternalEvaluation.Evaluated W.r P.ω c o)
    (ao : Next W.r a o) (act : Active W.r c a b τ ρ f)
    (dom : TypeRecords.Domain W τ) (ho : W.r h P.ω)
    (mh : Map W.r P.ω c b o h y) : y = h := by
  obtain ⟨K,hK⟩ := closedLevel (zf hyp) dom
  have small := (hK.level h).mpr (hK.nat ⟨P.ω,(UP.omegaReal _).mpr (D01_09e1.omega hyp),ho⟩)
  obtain ⟨r,rk,rt⟩ := rankInside (zf hyp) small
  have same := fix.edge _ _ _ _ _ _ ((ao a).mpr (.inr rfl)) ao act h (mapDomain mh).1 r rk rt
  exact (ev.total b o (.inr rfl) mh.1 h (mapDomain mh).1).unique mh same

section Edge
open TypeArchive InternalRecordTests
variable {N : Type u} [Nonempty N] {U : World N} {D : Data N} {A₀ : N}
  {H : {C // Hierarchy U C}} {j : N ↪ M}
  {c a o b L : M} [Nonempty (Carrier W P c o)] {V : World (Carrier W P c o)}
  {Q : Data (Carrier W P c o)} {A₁ : Carrier W P c o}

/-- The target's parameters are identified by composition from the root.
The two comparisons on the image fields are used at the actual values
of the transported parent record, before recovering the additional slot. -/
theorem realizeOnEdge
    (hw : assumptions W P A) (hu : assumptions U D A₀) (hv : assumptions V Q A₁)
    (J : Inclusion U W j) (E : Inclusion V W (projection W P c o))
    (jx : j D.X = P.X) (jo : j D.ω = P.ω) (jy : j D.Y = P.Y) (jd : j D.δ = P.δ)
    (ex : Q.X.val = P.X) (eo : Q.ω.val = P.ω) (ey : Q.Y.val = P.Y) (ed : Q.δ.val = P.δ)
    (ms : ImageAt W P c o P.S Q.S.val) (mg : ImageAt W P c o P.γ Q.γ.val)
    {k v t l m κ y r p lab τ d : N}
    (req : request U D H k v t l m κ y r) (ip : insertBeforeLast U k l m p)
    (hl : Internal.labels U l lab) (dom : TypeRecords.Domain U τ)
    (fin : InternalIteration.Finite W.r P.ω c o) (bd : Bounds W P c o)
    (stages : InternalStages.Result W.r P.ω c o)
    {ρ g i f : M} (ao : Next W.r a o) (act : Active W.r c a b (j τ) ρ g)
    (io : W.r i P.ω) (ik : Next W.r i (j k))
    (df : InternalIteration.Domain W.r P.ω c b f) (gf : graphOn W.r f i)
    (old : Realization W P c b L i f (Internal.pack W (j l) (j τ) (j d)) true)
    (members : ∀ x z, Map W.r P.ω c b o (j τ) x → Map W.r P.ω c b o (j d) z →
      W.r (j κ) x ∧ W.r (j (lowerCode U l m p κ y lab)) z) :
    ∃ g' f' w', Section W P c o (j k) (j v) (j t) g' ∧
      Map W.r P.ω c b o f f' ∧ cut W.r g' i f' ∧
      Realization W P c o L (j k) g' (j (Internal.pack U m κ y)) false ∧
      Map W.r P.ω c b o (Internal.pack W (j l) (j τ) (j d)) w' ∧
      Inserted W P c o (j k) (j (Internal.pack U m κ y)) w' (j p) ∧
      ∃ z, graphValue W.r g' i z := by
  have ext := (stages.active a o b _ _ _ ((ao a).mpr (.inr rfl)) ao act).realizes.extended
  have ev := ext.1
  have anc := ext.2.1
  have fix := boundedFixation hw fin bd
  obtain ⟨G,S,B,δ,i',k',l',x,η,K,Y,f',dg,rx,⟨si,sk,hd,last,gf',entries⟩,
      mf,mi,mδ,mτ,md,mw,⟨S₀,ms₀,ms'⟩,⟨L₀,ml₀,ml'⟩⟩ :=
    Transport.parent (zf hw) (stages.models b anc.1) (zfc hv) (fun u v => (E.mem u v).symm)
      (stages.elementary b o anc) df gf old
  have mS : ImageAt W P c o P.S S.val :=
    (ev.compose _ b o (.inr rfl) ms₀.1 anc _ _).mpr ⟨S₀,ms₀,ms'⟩
  have mL : ImageAt W P c o L B.val :=
    (ev.compose _ b o (.inr rfl) ml₀.1 anc _ _).mpr ⟨L₀,ml₀,ml'⟩
  have sameS : S = Q.S := Subtype.ext
    ((ev.total _ o (.inr rfl) ms.1 _ (mapDomain ms).1).unique mS ms)
  have sameδ : δ = Q.δ := Subtype.ext
    (((ev.total b o (.inr rfl) anc _ (mapDomain mδ).1).unique mδ (fix.delta b o anc)).trans ed.symm)
  rw [sameS] at hd
  rw [sameδ] at rx
  have ei := edgeLengthFixed hw fix ev ao act ((InternalRecordTests.domain J _).mp dom) io mi
  have ek : j k = k'.val := by
    have ik' : Next W.r i'.val k'.val := (InternalRecordTests.succ E _ _).mp si
    rw [ei] at ik'
    exact succEq (zf hw) ik ik'
  obtain ⟨lt,mem⟩ := members _ _ mτ md
  obtain ⟨g',sec,ct,real,ins,z,gz⟩ :=
    completeInsertion hw hu hv J E dg (stages.closed o anc.2.1)
      jx jo jy jd ex eo ey ed ms mg req ip hl ek si sk mL rx lt mem hd last gf' entries
  rw [ei] at ct gz
  exact ⟨g',f'.val,_,sec,mf,ct,real,mw,ins,z,gz⟩

end Edge

set_option maxHeartbeats 1600000 in
/-- At positive length the request is read in the even stage. Its extender
acts on the earlier odd stage that supplied the preceding response. -/
theorem extendPositive
    (members : InternalOddComparison.Expected.members.{u})
    (images : InternalOddImages.Expected.images.{u})
    (legal : InternalOddLegality.Expected.legal.{u})
    {H : {C // Hierarchy W C}} {T L L₁ R Γ n s c a q G : M}
    (hw : assumptions W P A) (dh : Defined W H) (ls : listing W P T)
    (ind : indiscernibles W P H L L₁) (hc : construction W P H T L L₁ R Γ)
    (pr : Prefix W P T L R Γ n s c a q G) (nz : n ≠ W.num 0) :
    ∃ c' o g u κ r, Extension W P T L Γ n s c a q G c' o g u κ r := by
  have fin := pr.2.2.2.1
  have bd := pr.2.2.2.2.1
  have tree := pr.2.2.2.2.2.2.2.1
  have nodeA : Node W.r P.ω c a := by
    obtain ⟨_,mr,_⟩ := tree
    exact mr.1.2.1
  have atCode := images W P A H T L L₁ R Γ hw dh ls ind hc
  -- Work first in the supplier at a, with q pulled back from the image tree.
  obtain ⟨stages,atNode⟩ := atCode c a fin bd
  obtain ⟨neU,U,relU,D,A',H',L',L₁',R',Γ',T',dh',hu,hc',mΓ,_,_,_,et,jx,jy,jo,jd,jθ,inside⟩ :=
    atNode a nodeA
  obtain ⟨Q,eq,qr⟩ := inside q tree
  have J := (stageModel (zf hw) (stages.models a nodeA) relU).2
  obtain ⟨k,v,t,l,m,κ,y,r,j,x,τ,d,p,i,w,pos,req,ins,asked,jn,tj,ct,ik,entry,th,cmp,
      ad,tk,el,e,ge,geW,crit,rd,inc,high,highW,ina,strength,K,B,ik',ib,low,lab,hl,changed⟩ :=
    positiveSupply hw ls pr nz J hu dh' hc' eq qr et jo jd jθ mΓ
  have ok := legal W P A hw c a U ⟨J.ground,J.outer,J.members⟩ D A' hu jo jd e ge
    (by rw [crit]; exact ad.2.1) ina strength (by rw [crit]; exact th) rd
  rw [crit] at ok
  -- Change the parent using agreement up to the earlier response's limit.
  obtain ⟨c',o,b,_,f,lim,ao,same,st,fin',bd',act,mark,prev,ba,gj,_,sec,real,dl,tl,agree⟩ :=
    applyToParent hw ls pr jn tj ct ik entry (stages.evaluated a nodeA)
      (fun z z' za zz' pad => (stages.pads z z' za zz' pad).2.1)
      (fun z z' b' k' r' g' za zz' ac =>
        (stages.active z z' b' k' r' g' za zz' ac).agreement) th rd ok inc
  obtain ⟨stages',atNode'⟩ := atCode c' o fin' bd'
  have edge := stages'.active a o b _ _ _ ((ao a).mpr (.inr rfl)) ao act
  have nodeO := edge.realizes.extended.2.1.2.1
  obtain ⟨neV,V,relV,D',A'',_,_,_,_,_,_,_,hv,_,_,_,ms,mg,_,ex,ey,eo,ed,_,_⟩ :=
    atNode' o nodeO
  have E := (stageModel (zf hw) (stages'.models o nodeO) relV).2
  -- Use the same insertion and labelled test on the new edge from b to o.
  have transferred := members W P A hw c a fin bd U J.ground J.outer J.members D A' hu jo jd
    l m p τ d κ y K B lab e ad (requestAdmissible (zf hu) req) tk el crit ge ina strength high
    ik' ib low hl changed c' o b ao same st fin' bd' stages' ba act lim dl tl agree
  have sec' := sectionStable st (.inl ba) sec
  obtain ⟨df,_,_,_,_,_,seqf,_⟩ := sec'
  have real' := realizationStable st (.inl ba) real
  have io := (omegaOrder W.r (zf hw) _ (D01_09e1.omega hw)).1 _ pos.2.2.1 i.val
    ((ik i.val).mpr (.inr rfl))
  obtain ⟨g,f',w',newSec,mf,cutG,newReal,mw,inserted,z,gz⟩ :=
    realizeOnEdge hw hu hv J E jx jo jy jd ex eo ey ed ms mg req ins hl ad.1.2.1
      fin' bd' stages' ao act io ik df seqf.1 real' transferred
  refine ⟨c',o,g,(Internal.pack U m κ y).val,κ.val,r.val,ao,same,st,fin',bd',stages'.table,
    k.val,v.val,t.val,pos,asked,newSec,?_,newReal,fun h => (nz h).elim,fun _ => ?_⟩
  · exact ⟨fun h => (nz h).elim,fun _ =>
      ⟨j.val,i.val,b,f,f',prev,.inr ⟨_,_,_,act⟩,gj,mf,cutG⟩⟩
  exact ⟨j.val,i.val,b,x.val,_,l.val,τ.val,d.val,p.val,_,_,w',z,prev,entry,rfl,
    comparisonStable st (.inr rfl) cmp,act,geW,highW,mark,⟨lim,dl,tl,agree⟩,
    edge.agreement,mw,inserted,gz⟩

/-- The prefix at zero, one odd extension for every internal prefix,
and one set-coded selection for all these requests. -/
theorem extend_conditional
    (members : InternalOddComparison.Expected.members.{u})
    (step : InternalOddDefinability.Expected.step.{u})
    (images : InternalOddImages.Expected.images.{u})
    (legal : InternalOddLegality.Expected.legal.{u}) : Expected.extend.{u} := by
  intro M _ W P A H T L L₁ R Γ hw dh ls ind hc
  refine ⟨emptyPrefix hw hc,?_,selectionOfDef hw (step W P A H T L L₁ R Γ hw dh ls ind hc)⟩
  intro n s c a q G pr
  by_cases zero : n = W.num 0
  · subst n
    exact extendZero hw dh ls ind hc pr
  exact extendPositive members images legal hw dh ls ind hc pr zero

end PC2D1.FND06.InternalOddRound

universe v8_closure_09d799519cdb6178_u0
def _root_.«PC2D1».«FND06».«InternalOddRound».«Interface».«Prefix» : _root_.«PC2D1».«FND06».«InternalOddRound».«Expected».«PrefixType».{v8_closure_09d799519cdb6178_u0} :=
  @_root_.«PC2D1».«FND06».«InternalOddRound».«Interface».«Prefix_conditional».{v8_closure_09d799519cdb6178_u0}
theorem _root_.«PC2D1».«FND06».«InternalOddRound».«extend» : _root_.«PC2D1».«FND06».«InternalOddRound».«Expected».«extend».{v8_closure_09d799519cdb6178_u0} :=
  @_root_.«PC2D1».«FND06».«InternalOddRound».«extend_conditional».{v8_closure_09d799519cdb6178_u0} (@_root_.«PC2D1».«FND06».«InternalOddComparison».«members».{v8_closure_09d799519cdb6178_u0}) (@_root_.«PC2D1».«FND06».«InternalOddDefinability».«step».{v8_closure_09d799519cdb6178_u0}) (@_root_.«PC2D1».«FND06».«InternalOddImages».«images».{v8_closure_09d799519cdb6178_u0}) (@_root_.«PC2D1».«FND06».«InternalOddLegality».«legal».{v8_closure_09d799519cdb6178_u0})
