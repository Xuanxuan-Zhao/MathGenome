import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CertificateCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mostowski

namespace PC2D1.FND06.CertificateCollapse
open LevelCertificates LevelCertificates.Birth LevelCertificates.TruthBits LevelCertificates.Certificate
variable {w r u : RealCode} {f : ℕ → V} {T : Answers}

private abbrev Nodes (w : RealCode) := {x // dom w x}
private def relation (w : RealCode) (x y : Nodes w) := edge w x.val y.val

private theorem foundation (s : shape w) (recL : recursion w) (sec : sections w T)
    (wf : WellFounded (time w)) : WellFounded (relation w) := by
  obtain ⟨_,_,_,_,_,levels,_,cover⟩ := s
  have atLevel (j : ℕ) : ∀ n, stage w j n → ∀ x : Nodes w, edge w x.val n →
      Acc (relation w) x := by
    induction j using wf.induction with
    | h j ih =>
      intro n hn x hx
      by_cases succ : ∃ k, index w k ∧ Birth.next w k j
      · obtain ⟨k,hk,nxt⟩ := succ
        obtain ⟨d,hd⟩ := levels k hk
        have lt : time w k j := ⟨hk,hn.1,(nxt k hk.1).mpr (.inr rfl)⟩
        obtain ⟨c,v,hcv⟩ := ((recL.2 k j d n hd hn nxt).1 _ x.property).mp hx
        have ext := (sec d _ c v hd.2.1 x.property).mp hcv
        exact Acc.intro x fun y hy =>
          ih k lt d hd y (((ext.2.2.2 y.val y.property).mp hy).1)
      · obtain ⟨k,d,lt,hd,hxd⟩ := (recL.1 j n hn succ _).mp ⟨x.property,hx⟩
        exact ih k lt d hd x hxd.2
  constructor
  intro x
  obtain ⟨j,n,hn,hx⟩ := cover _ x.property
  exact atLevel j n hn x hx

private theorem makeCopy (s : shape w) (wf : WellFounded (relation w)) :
    ∃ f, Copy w f := by
  classical
  have extR : ∀ x y, (∀ t, relation w t x ↔ relation w t y) → x = y := by
    intro x y e
    apply Subtype.ext
    apply s.1 _ _ x.property y.property
    intro t
    exact and_congr_right fun ht => e ⟨t,ht⟩
  obtain ⟨_,g,iso,im,_⟩ := Mostowski.externalCollapse (relation w) wf extR
  let a : ℕ → V := fun x => if hx : dom w x then g ⟨x,hx⟩ else ∅
  have ag (x) (hx : dom w x) : a x = g ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨a,⟨?_,?_⟩⟩
  · intro x hx y hy e
    rw [ag x hx, ag y hy] at e
    exact congrArg Subtype.val (iso.2.2.1 e)
  intro x hx z
  rw [ag x hx, im]
  constructor
  · rintro ⟨y,ey,rfl⟩
    exact ⟨y.val,⟨y.property,ey⟩,ag _ y.property⟩
  · rintro ⟨y,ey,rfl⟩
    exact ⟨⟨y,ey.1⟩,ey.2,(ag _ ey.1).symm⟩

theorem edge_iff (C : Copy w f) {x y} (hx : dom w x) (hy : dom w y) :
    edge w x y ↔ f x ∈ f y := by
  rw [C.image y hy]
  refine ⟨fun e => ⟨x,⟨hx,e⟩,rfl⟩,?_⟩
  rintro ⟨t,ht,e⟩
  exact (C.inj ht.1 hx e) ▸ ht.2

theorem indexOrdinal : Expected.indexOrdinal := by
  intro w f s C
  obtain ⟨_,closed,_,tr,lim,_⟩ := s
  let J := {j // index w j}
  let I := ZFSet.range (fun j : J => f j.val)
  have memI (x : V) : x ∈ I ↔ ∃ j, index w j ∧ f j = x := by
    unfold I
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨j,e⟩ => ⟨j.val,j.property,e⟩,fun ⟨j,h,e⟩ => ⟨⟨j,h⟩,e⟩⟩
  have step {j x} (hj : index w j) (hx : x ∈ f j) :
      ∃ k, time w k j ∧ f k = x := by
    obtain ⟨k,hk,e⟩ := (C.image j hj.1 x).mp hx
    exact ⟨k,⟨closed _ _ hj hk,hj,hk.2⟩,e⟩
  have link (j l) (hj : index w j) (hl : index w l) :
      time w j l ↔ f j ∈ f l :=
    ⟨fun h => (edge_iff C hj.1 hl.1).mp h.2.2,
     fun h => ⟨hj,hl,(edge_iff C hj.1 hl.1).mpr h⟩⟩
  refine ⟨I,⟨?_,?_⟩,?_,?_,memI,link⟩
  · intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := (memI x).mp hx
    obtain ⟨k,hk,e⟩ := step hj hy
    exact (memI y).mpr ⟨k,hk.1,e⟩
  · intro x y z xy yz hz
    obtain ⟨j,hj,rfl⟩ := (memI z).mp hz
    obtain ⟨k,hk,rfl⟩ := step hj yz
    obtain ⟨l,hl,rfl⟩ := step hk.1 xy
    exact (link l j hl.1 hj).mp (tr l k j hl hk)
  · let g : J → {x : V // x ∈ I} :=
      fun j => ⟨f j.val,(memI _).mpr ⟨j.val,j.property,rfl⟩⟩
    have onto : Function.Surjective g := by
      intro x
      obtain ⟨j,hj,e⟩ := (memI _).mp x.property
      exact ⟨⟨j,hj⟩,Subtype.ext e⟩
    exact onto.countable
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := (memI x).mp hx
    obtain ⟨l,hl⟩ := lim j hj
    exact ⟨f l,(memI _).mpr ⟨l,hl.2.1,rfl⟩,(link _ _ hj hl.2.1).mp hl⟩

theorem numeral_iff (C : Copy w f) (num : numeric w r u) (x k : ℕ) :
    u (Nat.pair x k) ↔ dom w x ∧ f x = vn k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    have mem (z : V) : z ∈ vn k ↔ ∃ j < k, vn j = z := by
      rw [vn, ZFSet.mem_range]
      exact ⟨fun ⟨j,e⟩ => ⟨j,j.isLt,e⟩,fun ⟨j,l,e⟩ => ⟨⟨j,l⟩,e⟩⟩
    rw [num.1 x k]
    apply and_congr_right
    intro hx
    constructor
    · rintro ⟨edges,cover⟩
      apply ZFSet.ext
      intro z
      rw [C.image x hx,mem]
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨j,l,e⟩ := (edges y).mp hy
        exact ⟨j,l,((ih j l y).mp e).2.symm⟩
      · rintro ⟨j,l,rfl⟩
        obtain ⟨y,hy,e⟩ := cover j l
        exact ⟨y,hy,((ih j l y).mp e).2⟩
    intro eq
    constructor
    · intro y
      constructor
      · intro hy
        have hy' := (edge_iff C hy.1 hx).mp hy.2
        rw [eq,mem] at hy'
        obtain ⟨j,l,e⟩ := hy'
        exact ⟨j,l,(ih j l y).mpr ⟨hy.1,e.symm⟩⟩
      · rintro ⟨j,l,e⟩
        obtain ⟨hy,ey⟩ := (ih j l y).mp e
        refine ⟨hy,(edge_iff C hy hx).mpr ?_⟩
        rw [eq,mem]
        exact ⟨j,l,ey.symm⟩
    · intro j l
      have hj : vn j ∈ f x := eq.symm ▸ (mem _).mpr ⟨j,l,rfl⟩
      obtain ⟨y,hy,e⟩ := (C.image x hx _).mp hj
      exact ⟨y,hy,(ih j l y).mpr ⟨hy.1,e⟩⟩

open JointFoundations.FND02

private theorem truth (C : Copy w f)
    (pred : ∀ x, dom w x → (bit w (.predicate x) ↔ ∃ k, f x = vn k ∧ r k))
    (ht : honest w T) (n) (hn : dom w n) (a v c h) :
    T n a v c h ↔ setTruth (dom w) f r (f n) a v c h := by
  induction c using Nat.strong_induction_on generalizing h with
  | h c ih =>
    rw [ht,setTruth]
    simp only [exists_prop]
    refine and_congr_right fun _ => exists_congr fun t => exists_congr fun x =>
      exists_congr fun y => and_congr_right fun e => ?_
    subst c
    have lx : x < Codes.node t x y :=
      Nat.lt_succ_of_le ((Nat.left_le_pair x y).trans (Nat.right_le_pair _ _))
    have ly : y < Codes.node t x y :=
      Nat.lt_succ_of_le ((Nat.right_le_pair x y).trans (Nat.right_le_pair _ _))
    unfold clause setClause
    refine or_congr (exists_congr fun b => exists_congr fun d =>
      and_congr_right fun hb => and_congr_right fun hd => ?_)
      (or_congr (and_congr Iff.rfl (exists_congr fun b => and_congr_right fun hb => ?_))
        (or_congr ?_ (and_congr Iff.rfl (forall_congr' fun b => imp_congr_right fun hb => ?_))))
    · have beq : b = d ↔ f b = f d := ⟨congrArg f,fun e => C.inj hb hd e⟩
      rw [beq,edge_iff C hb hd]
    · rw [pred b hb]
    · rw [ih x lx, ih y ly]
    · exact imp_congr (edge_iff C hb hn) (ih x lx (h ++ [b]))

theorem collapseTruth : Expected.collapseTruth := by
  intro r z hz
  obtain ⟨⟨s,recL,num,_,ht,sec⟩,wf⟩ := hz
  obtain ⟨f,C⟩ := makeCopy s (foundation s recL sec wf)
  have pred : ∀ x, dom (page z 0) x →
      (bit (page z 0) (.predicate x) ↔ ∃ k, f x = vn k ∧ r k) := by
    intro x hx
    rw [num.2 x hx]
    exact exists_congr fun k => and_congr ((numeral_iff C num x k).trans
      ⟨And.right,fun e => ⟨hx,e⟩⟩) Iff.rfl
  exact ⟨f,C,pred,truth C pred ht⟩

end PC2D1.FND06.CertificateCollapse
