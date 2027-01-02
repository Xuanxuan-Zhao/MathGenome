import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalJoin
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranchCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
namespace PC2D1.FND06.InternalJoin
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration InternalOddRound
  InternalPrefixes D01_09c2
universe u
set_option maxHeartbeats 1800000
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {A T L R Γ F x n m a b c s q G t i j k y z : M}
  {N : M → Set M} {J : M → M → M → M}

private theorem graphOf (Z : modelsZF W.r) (a : M) (r : M → M → Prop)
    (dr : Def₂ W.r r) (h : ∀ i, W.r i a → ∃! y, r i y) :
    ∃ g, graphOn W.r g a ∧ ∀ i y, graphValue W.r g i y ↔ W.r i a ∧ r i y := by
  obtain ⟨l,p,v,e⟩ := D.binary (R := r) (dr true false)
  obtain ⟨g,hg,hv⟩ := (exactGraph W.r Z p v a (by simp_rw [e]; exact h)).exists
  exact ⟨g,hg,fun i y => (hv i y).trans (and_congr_right' (e i y))⟩

private theorem segSub (Z : modelsZF W.r) (g : graphOn W.r x k)
    (p : cut W.r x i s) (r : cut W.r x j t) (le : setIncl W.r i j) :
    setIncl W.r s t := by
  apply graphSub Z p.1
  intro l hl y hy
  obtain ⟨w,hw⟩ := (r.1.1.2 l (le _ hl)).exists
  rwa [vals g (gvSub p.2 hy) (gvSub r.2 hw)]

private theorem segVal (_Z : modelsZF W.r) (g : graphOn W.r x k)
    (p : cut W.r x i s) (h : W.r j i) (v : graphValue W.r x j y) :
    graphValue W.r s j y := by
  obtain ⟨w,hw⟩ := (p.1.1.2 j h).exists
  rwa [vals g v (gvSub p.2 hw)]

section
variable (h : assumptions W P A)
include h

private theorem cmp (hi : W.r i P.ω) (hj : W.r j P.ω) :
    Le W.r i j ∨ W.r j i := by
  rcases (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ hj |>.2.2.2.1 i hi with e|e|e
  · exact .inl (.inl e)
  · exact .inl (.inr e)
  · exact .inr e

private theorem inside (hj : W.r j P.ω) (ij : Le W.r i j) : setIncl W.r i j := by
  rcases ij with e|rfl
  · exact (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ hj |>.1 _ e
  · exact fun _ => id

private theorem below (hj : W.r j P.ω) (ij : W.r i j) : W.r i P.ω :=
  (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).1 _ hj _ ij

private theorem indNat (p : M → Prop) (dp : D W.r (fun s : Unit → M => p (s ())))
    (base : p (W.num 0)) (step : ∀ i j, W.r i P.ω → Next W.r i j → p i → p j) :
    ∀ i, W.r i P.ω → p i := by
  apply setInduction (zf h) (P := fun i => W.r i P.ω → p i) ((dparam () _).imp dp)
  intro i ih hi
  rcases (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ hi |>.2.2.1 with e|⟨j,hj,u⟩
  · rwa [show i = W.num 0 from setExt (zf h) fun z => iff_of_false (e z) (W.zero z)]
  · exact step j i hj u (ih j ((u _).mpr (.inr rfl)) hj)

private theorem getSeg (hx : Omega.finiteSeq W.r P.X P.ω x) (hi : W.r i P.ω) :
    ∃ s, cut W.r x i s ∧ Omega.finiteSeq W.r P.X i s := by
  obtain ⟨s,r⟩ := (existsRestriction W.r (zf h) x i).exists
  have g := restrOn (zf h) hx.1 ((omegaOrder W.r (zf h) _ (D01_09e1.omega h)).1 _ hi) r
  exact ⟨s,⟨g,fun z hz => ((r z).mp hz).1⟩,g,fun j y v => hx.2 _ _ ((restrictionValue (zf h) r).mp v).2⟩

private theorem twiceBound (hn : W.r n P.ω) (ha : Twice W n a) : W.r a P.ω ∧ Le W.r n a := by
  obtain ⟨d,f,nd,g,v,u,step⟩ := ha
  let p := fun i => W.r i d → ∀ y, graphValue W.r f i y → W.r y P.ω ∧ Le W.r i y
  have dp : D W.r (fun s : Unit → M => p (s ())) := by
    unfold p Le
    repeat' first | refine dparam _ _ | refine dgraph _ _ _ | refine D.mem _ _ _
                  | refine deq _ _ _ | apply D.imp | apply D.all | apply D.and | apply dor
  refine (indNat h p dp ?_ ?_ n hn ((nd _).mpr (.inr rfl)) a u)
  · intro _ y vy
    rw [vals g vy v]
    exact ⟨zeroNat h,.inr rfl⟩
  intro i j hi ij ih jd w vw
  have id' := (inside h (succNat h hn nd) (.inl jd)) i ((ij _).mpr (.inr rfl))
  have in' : W.r i n := by
    rcases (nd _).mp jd with e|rfl
    · exact inside h hn (.inl e) _ ((ij _).mpr (.inr rfl))
    · exact (ij _).mpr (.inr rfl)
  obtain ⟨j',x,y,z,ij',vx,xy,yz,vz⟩ := step i in'
  obtain rfl := succEq (zf h) ij ij'
  rw [vals g vw vz]
  obtain ⟨hx,le⟩ := ih id' x vx
  refine ⟨succNat h (succNat h hx xy) yz,.inl ((yz _).mpr ?_)⟩
  obtain ⟨l,hl,il,gap⟩ := (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ hi |>.2.2.2.2
  obtain rfl := succEq (zf h) ij il
  rcases le with lt|rfl
  · exact .inl ((xy _).mpr (gap x hx |>.1 lt).symm)
  · exact .inr (succEq (zf h) ij xy)
end

private def Row (W : World M) (F x n s c a : M) :=
  cut W.r x n s ∧ ∃ q G, Entry W F s n c a q G

private theorem rowD (Z : modelsZF W.r) (F x : M) {α : Type} (n s c a : α) :
    D W.r (fun v => Row W F x (v n) (v s) (v c) (v a)) := by
  apply D.and
  · exact (dCut none (some n) (some s)).sub (fun i => i.elim (.inr x) Sum.inl)
  apply D.ex
  apply D.ex
  unfold Entry key
  apply (dTermValue (W := W) (α := Option (Option (Option α))) none
    (some (some (some s))) (f := fun v =>
      W.pair (v (some (some (some n)))) (W.pair (v (some (some (some s))))
        (W.pair (v (some (some (some c)))) (W.pair (v (some (some (some a))))
          (W.pair (v (some (some none))) (v (some none)))))))
    (by repeat' first | refine tvar _ | apply tpair Z)).sub
      (fun i => i.elim (.inr F) Sum.inl)

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x)
include fam
omit [Nonempty M] in
private theorem rowInfo (r : Row W F x n s c a) :
    W.r n P.ω ∧ Twice W n a ∧ InternalIteration.Finite W.r P.ω c a ∧
    InternalStages.Result W.r P.ω c a := by
  obtain ⟨_,q,G,e⟩ := r
  have v := fam.valid _ _ _ _ _ _ e
  exact ⟨v.1,v.2.2.1,v.2.2.2.1,fam.stages _ _ _ _ _ _ e⟩

include h hx
private theorem rows (hn : W.r n P.ω) : ∃ s c a, Row W F x n s c a := by
  obtain ⟨s,r,sq⟩ := getSeg h hx hn
  obtain ⟨c,a,q,G,e⟩ := fam.total _ _ hn sq
  exact ⟨s,c,a,r,q,G,e⟩

private theorem cover (hi : W.r i P.ω) : ∃ n s c a, Row W F x n s c a ∧ W.r i a := by
  obtain ⟨n,hn,v⟩ := (D01_09e1.omega h).1.2 i hi
  obtain ⟨s,c,a,r⟩ := rows h fam hx hn
  have info := rowInfo fam r
  exact ⟨n,s,c,a,r,inside h info.2.2.1.1 (twiceBound h hn info.2.1).2 _ ((v i).mpr (.inr rfl))⟩

private theorem rowMono {d} (r : Row W F x n s c a) (u : Row W F x m t d b)
    (nm : Le W.r n m) : cut W.r d a c := by
  have sub := segSub (zf h) hx.1 r.1 u.1 (inside h (rowInfo fam u).1 nm)
  obtain ⟨_,_,er⟩ := r.2
  obtain ⟨_,_,eu⟩ := u.2
  exact (fam.agree _ _ _ _ _ _ _ _ _ _ _ _ er eu sub).2.2.1

-- Replacement on ω uses the unique edge value occurring in some prefix.
private theorem glue :
    ∃ t, graphOn W.r t P.ω ∧ ∀ n s c a, Row W F x n s c a → cut W.r t a c := by
  let r := fun i y => ∃ n s c a, Row W F x n s c a ∧ graphValue W.r c i y
  have dr : Def₂ W.r r := by
    intro α i y
    unfold r
    repeat' first | refine rowD (zf h) _ _ _ _ _ _ | refine graphD _ _ _ _ | apply D.ex | apply D.and
  have total (i) (hi : W.r i P.ω) : ∃! y, r i y := by
    obtain ⟨n,s,c,a,p,ia⟩ := cover h fam hx hi
    have u := rowInfo fam p
    have g := u.2.2.1.2.2.1
    obtain ⟨y,v⟩ := (g.1.2 i ia).exists
    refine ⟨y,⟨_,_,_,_,p,v⟩,?_⟩
    rintro z ⟨m,t,d,b,w,l⟩
    have f := rowInfo fam w
    rcases cmp h u.1 f.1 with le|lt
    · exact vals f.2.2.1.2.2.1 l (gvSub (rowMono h fam hx p w le).2 v)
    · exact vals g (gvSub (rowMono h fam hx w p (.inl lt)).2 l) v
  obtain ⟨t,g,e⟩ := graphOf (zf h) _ r dr total
  refine ⟨t,g,?_⟩
  intro n s c a p
  have f := (rowInfo fam p).2.2.1
  exact ⟨f.2.2.1,graphSub (zf h) f.2.2.1 fun i hi y v =>
    (e i y).mpr ⟨below h f.1 hi,_,_,_,_,p,v⟩⟩
end

private theorem padIff (Z : modelsZF W.r) (g : graphOn W.r t P.ω)
    (p : cut W.r t a c) (hi : W.r i a) : Pad W.r c i ↔ Pad W.r t i :=
  ⟨fun ⟨z,v,hz⟩ => ⟨z,gvSub p.2 v,hz⟩,fun ⟨z,v,hz⟩ => ⟨z,segVal Z g p hi v,hz⟩⟩

private theorem activeIff {r f} (Z : modelsZF W.r) (g : graphOn W.r t P.ω)
    (p : cut W.r t a c) (hi : W.r i a) : Active W.r c i b k r f ↔ Active W.r t i b k r f :=
  ⟨fun ⟨x,y,z,v,hz⟩ => ⟨x,y,z,gvSub p.2 v,hz⟩,
    fun ⟨x,y,z,v,hz⟩ => ⟨x,y,z,segVal Z g p hi v,hz⟩⟩

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x)
    (g : graphOn W.r t P.ω) (sub : ∀ n s c a, Row W F x n s c a → cut W.r t a c)
include h fam g sub

-- The finite evaluation theorem applies to every code with the same initial edges.
private theorem stableRow (p : Row W F x n s c a) :
    InternalEvaluation.Stable W.r P.ω c t a := by
  have info := rowInfo fam p
  have fin := info.2.2.1
  have node : Node W.r P.ω c a := by
    refine ⟨fin.1,?_⟩
    rcases (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ fin.1 |>.2.2.1 with z|⟨i,_,e⟩
    · exact .inl z
    obtain ⟨y,v⟩ := (fin.2.2.1.1.2 i ((e i).mpr (.inr rfl))).exists
    exact .inr ⟨i,y,e,v⟩
  have r := sub _ _ _ _ p
  exact (info.2.2.2.stable _ node t fun _ hi _ =>
    ⟨gvSub r.2,segVal (zf h) g r hi⟩).1

include hx in
private theorem nice : OmegaTree W.r P.ω t := by
  refine ⟨D01_09e1.omega h,g,?_⟩
  intro i hi
  obtain ⟨n,s,c,a,p,ia⟩ := cover h fam hx hi
  have fin := (rowInfo fam p).2.2.1
  have r := sub _ _ _ _ p
  have st := stableRow h fam g sub p
  have tr := inside h fin.1 (.inl ia)
  rcases fin.2.2.2 i ia with pad|⟨b,k,l,f,act,bi,leg,mark,inc⟩
  · exact .inl ((padIff (zf h) g r ia).mp pad)
  have ba : W.r b a := bi.elim (tr b) (fun e => e.symm ▸ ia)
  refine .inr ⟨b,k,l,f,(activeIff (zf h) g r ia).mp act,bi,?_,?_,?_⟩
  · rw [← funext (fun x => propext ((st.1 i (.inl ia)).1 x)),
        ← funext (fun x => propext ((st.1 b (.inl ba)).1 x))]
    exact leg
  · intro lt
    obtain ⟨j,d,u,v,w,bj,ji,ac,kv,pads⟩ := mark lt
    have ja := tr j ji
    refine ⟨j,d,u,v,w,bj,ji,(activeIff (zf h) g r ja).mp ac,kv,?_⟩
    intro m bm mj
    exact (padIff (zf h) g r (inside h fin.1 (.inl ja) m mj)).mp (pads m bm mj)
  · intro j d u v w ji ac
    exact inc _ _ _ _ _ ji ((activeIff (zf h) g r (tr _ ji)).mpr ac)
end

private theorem predDouble (h : assumptions W P A) (hi : W.r i P.ω) (ij : Next W.r i j) (d : Twice W j b) :
    ∃ a o, Twice W i a ∧ Next W.r a o ∧ Next W.r o b := by
  have Z := zf h
  obtain ⟨m,f,jm,g,v,u,r⟩ := d
  have lt := (ij i).mpr (.inr rfl)
  obtain ⟨l,a,o,b',il,va,ao,ob,vb⟩ := r i lt
  obtain rfl := succEq Z ij il
  obtain rfl := vals g u vb
  obtain ⟨s,e⟩ := (existsRestriction W.r Z f j).exists
  have sub : setIncl W.r j m := fun z hz => (jm z).mpr (.inl hz)
  have res {x y} (hx : W.r x j) (hy : graphValue W.r f x y) : graphValue W.r s x y :=
    (restrictionValue Z e).mpr ⟨hx,hy⟩
  have hz : W.r (W.num 0) j := by
    by_contra no
    have hi : W.r (W.num 0) m := (g.1.1 _).mpr ⟨_,v⟩
    rcases (jm _).mp hi with h|eq
    · exact no h
    · exact W.zero _ (eq.symm ▸ lt)
  refine ⟨a,o,⟨j,s,ij,restrOn Z g sub e,res hz v,res lt va,?_⟩,ao,ob⟩
  intro k hk
  have kj := (ij k).mpr (.inl hk)
  obtain ⟨l,x,y,z,kl,vx,xy,yz,vz⟩ := r k kj
  have lm := (g.1.1 l).mpr ⟨_,vz⟩
  have lj : W.r l j := by
    rcases (jm _).mp lm with h|rfl
    · exact h
    obtain rfl := uniquePred Z kl ij
    exact False.elim <| ((omegaOrder W.r Z _ (D01_09e1.omega h)).2 _ hi).2.1 hk
  exact ⟨l,x,y,z,kl,res kj vx,xy,yz,res lj vz⟩

private theorem doubleD {α : Type} (i a : α) :
    D W.r (fun s => Twice W (s i) (s a)) := by
  have dz {β : Type} (f : β) : D W.r (fun s => graphValue W.r (s f) (W.num 0) (W.num 0)) :=
    (graphD W.r true false false).sub fun b => if b then .inl f else .inr (W.num 0)
  unfold Twice
  repeat' first | refine dSucc _ _ | refine dGraph _ _ | refine graphD _ _ _ _ | refine dz _
                | refine D.mem _ _ _ | apply D.and | apply D.ex | apply D.all | apply D.imp

omit [Nonempty M] in
private theorem doubleZero (d : Twice W (W.num 0) a) : a = W.num 0 := by
  obtain ⟨_,_,_,g,v,u,_⟩ := d
  exact vals g u v

section
variable (h : assumptions W P A)
include h
private theorem irrefl (hi : W.r i P.ω) : ¬ W.r i i :=
  (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 i hi |>.2.1

private theorem uniqueDouble (hi : W.r i P.ω) (u : Twice W i a) (v : Twice W i b) : a = b := by
  let p := fun i => ∀ a b, Twice W i a → Twice W i b → a = b
  have dp : D W.r (fun s : Unit → M => p (s ())) := by
    unfold p
    repeat' first | refine doubleD _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  refine indNat h p dp ?_ ?_ _ hi _ _ u v
  · exact fun _ _ d e => (doubleZero d).trans (doubleZero e).symm
  intro n m hn nm ih a b u v
  obtain ⟨x,y,d,xy,ya⟩ := predDouble h hn nm u
  obtain ⟨z,w,e,zw,wb⟩ := predDouble h hn nm v
  obtain rfl := ih _ _ d e
  obtain rfl := succEq (zf h) xy zw
  exact succEq (zf h) ya wb
end


private def Pure (W : World M) (P : Data M) (a : M) :=
  ∃ n, W.r n P.ω ∧ Twice W n a

private theorem pureD {α : Type} (P : Data M) (a : α) :
    D W.r (fun s => Pure W P (s a)) :=
  D.ex ((dparam none P.ω).and (doubleD none (some a)))

section
variable (h : assumptions W P A)
include h

private theorem separated (hn : W.r n P.ω) (d : Twice W n b)
    (lt : W.r i n) (e : Twice W i a) (ao : Next W.r a y) : W.r y b := by
  let p := fun n => ∀ b, Twice W n b → W.r i n → W.r y b
  have dp : D W.r (fun s : Unit → M => p (s ())) := by
    unfold p
    repeat' first | refine doubleD _ _ | refine dLeft _ _ | apply D.imp | apply D.all
  refine indNat h p dp (fun _ _ hi => (W.zero i hi).elim) ?_ n hn b d lt
  intro k j hk kj ih z dz ij
  obtain ⟨v,w,dv,vw,wz⟩ := predDouble h hk kj dz
  rcases (kj i).mp ij with ik|rfl
  · exact (wz _).mpr (.inl ((vw _).mpr (.inl (ih _ dv ik))))
  · obtain rfl := uniqueDouble h hk e dv
    exact (wz _).mpr (.inr (succEq (zf h) ao vw))

private theorem strictDouble (hn : W.r n P.ω) (hb : W.r b P.ω) (d : Twice W n b)
    (lt : W.r i n) (e : Twice W i a) : W.r a b := by
  obtain ⟨y,_,v⟩ := (D01_09e1.omega h).1.2 a (twiceBound h (below h hn lt) e).1
  exact inside h hb (.inl (separated h hn d lt e v)) _ ((v _).mpr (.inr rfl))

private theorem reflectDouble (hn : W.r n P.ω) (hm : W.r m P.ω) (ha : W.r a P.ω)
    (u : Twice W n a) (v : Twice W m b) (ab : Le W.r a b) : Le W.r n m := by
  rcases cmp h hn hm with le|lt
  · exact le
  have ba := strictDouble h hn ha u lt v
  rcases ab with e|rfl
  · exact (irrefl h ha (inside h ha (.inl ba) _ e)).elim
  · exact (irrefl h ha ba).elim

private theorem pureSet : ∃ B, ∀ a, W.r a B ↔ W.r a P.ω ∧ Pure W P a :=
  TypeArchive.cutSet (zf h) P.ω (P := Pure W P) (pureD P ())

private theorem evenSet : ∃ B, Even W P B := by
  obtain ⟨B,e⟩ := TypeArchive.cutSet (zf h) P.ω (P := fun a => a = W.num 1 ∨ Pure W P a)
    (dor (teq () (tconst _)) (pureD P ()))
  refine ⟨B,fun a => (e a).trans (and_iff_right_of_imp ?_)⟩
  rintro (rfl|⟨n,hn,d⟩)
  · exact succNat h (zeroNat h) (W.succ 0)
  exact (twiceBound h hn d).1
end

private structure Diagram (W : World M) (P : Data M) (F x t : M) : Prop where
  tree : OmegaTree W.r P.ω t
  sub : ∀ n s c a, Row W F x n s c a → cut W.r t a c
  stable : ∀ n s c a, Row W F x n s c a → InternalEvaluation.Stable W.r P.ω c t a

private theorem parentEq (Z : modelsZF W.r) (g : graphOn W.r t n)
    (u : Parent W.r t i a) (v : Parent W.r t i b) : a = b := by
  have no {d k l f} (p : Pad W.r t i) (e : Active W.r t i d k l f) : False := by
    obtain ⟨z,v,hz⟩ := p
    obtain ⟨w,y,_,u,q,_⟩ := e
    obtain rfl := vals g v u
    exact pair_ne_zero W d y ((pairExists W.r Z _ _).unique (W.pairs _ _) q |>.trans
      (setExt Z fun j => iff_of_false (hz j) (W.zero j)))
  rcases u with ⟨p,rfl⟩|⟨k,l,f,u⟩ <;> rcases v with ⟨q,rfl⟩|⟨r,s,d,v⟩
  · rfl
  · exact (no p v).elim
  · exact (no q u).elim
  obtain ⟨x,y,_,e,p,_⟩ := u
  obtain ⟨w,z,_,e',p',_⟩ := v
  exact ((pairEquality W.r Z _ _ _ _ _ _ p p').mp (vals g e e')).1

private theorem linkEq (Z : modelsZF W.r) (g : graphOn W.r t n)
    (u : Link W.r t a j) (v : Link W.r t b j) : a = b := by
  obtain ⟨i,e,p⟩ := u
  obtain ⟨k,d,q⟩ := v
  obtain rfl := uniquePred Z e d
  exact parentEq Z g p q

private def OddIndex (W : World M) (P : Data M) (i b : M) :=
  W.r i P.ω ∧ ∃ a, Twice W i a ∧ Next W.r a b

private theorem oddD (P : Data M) {α : Type} (i b : α) :
    D W.r (fun s => OddIndex W P (s i) (s b)) :=
  (dparam _ _).and (D.ex ((doubleD (some i) none).and (dSucc none (some b))))

section
variable (h : assumptions W P A)
include h

private theorem oddNat (o : OddIndex W P i b) : W.r b P.ω := by
  obtain ⟨hi,_,d,e⟩ := o
  exact succNat h (twiceBound h hi d).1 e

private theorem oddStrict (o : OddIndex W P i a) (p : OddIndex W P j b) (lt : W.r i j) :
    W.r a b := by
  obtain ⟨_,_,u,v⟩ := o
  obtain ⟨hj,_,w,e⟩ := p
  exact (e _).mpr (.inl (separated h hj w lt u v))

private theorem oddUnique (o : OddIndex W P i a) (p : OddIndex W P i b) : a = b := by
  obtain ⟨hi,_,u,v⟩ := o
  obtain ⟨_,_,w,e⟩ := p
  obtain rfl := uniqueDouble h hi u w
  exact succEq (zf h) v e

private theorem oddInject (o : OddIndex W P i a) (p : OddIndex W P j a) : i = j := by
  rcases cmp h o.1 p.1 with (lt|eq)|gt
  · exact (irrefl h (oddNat h o) (oddStrict h o p lt)).elim
  · exact eq
  · exact (irrefl h (oddNat h p) (oddStrict h p o gt)).elim

private theorem disjointLines (o : OddIndex W P i a) (p : Pure W P a) : False := by
  obtain ⟨j,hj,d⟩ := p
  have ha := oddNat h o
  obtain ⟨hi,b,u,e⟩ := o
  have ba := (e b).mpr (.inr rfl)
  rcases cmp h hi hj with (lt|eq)|gt
  · exact irrefl h ha (separated h hj d lt u e)
  · subst j
    exact irrefl h ha ((uniqueDouble h hi u d) ▸ ba)
  · exact irrefl h ha (inside h ha (.inl ba) _ (strictDouble h hi (twiceBound h hi u).1 u gt d))

variable (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x)
include fam hx

private theorem twiceExists (hi : W.r i P.ω) : ∃ a, Twice W i a := by
  obtain ⟨_,_,_,r⟩ := rows h fam hx hi
  exact ⟨_,(rowInfo fam r).2.1⟩

private theorem oddExists (hi : W.r i P.ω) : ∃ a, OddIndex W P i a := by
  obtain ⟨a,d⟩ := twiceExists h fam hx hi
  obtain ⟨b,_,e⟩ := (D01_09e1.omega h).1.2 a (twiceBound h hi d).1
  exact ⟨b,hi,a,d,e⟩

private theorem zeroTwice : Twice W (W.num 0) (W.num 0) := by
  obtain ⟨a,d⟩ := twiceExists h fam hx (zeroNat h)
  rwa [doubleZero d] at d

private theorem oneOdd : OddIndex W P (W.num 0) (W.num 1) :=
  ⟨zeroNat h,_,zeroTwice h fam hx,W.succ 0⟩

private theorem parity (ha : W.r a P.ω) : Pure W P a ∨ ∃ i, OddIndex W P i a := by
  let p := fun a => Pure W P a ∨ ∃ i, OddIndex W P i a
  have dp : D W.r (fun s : Unit → M => p (s ())) :=
    dor (pureD _ _) (D.ex (oddD _ none (some ())))
  refine indNat h p dp (.inl ⟨_,zeroNat h,zeroTwice h fam hx⟩) ?_ a ha
  rintro a b _ ab (⟨i,hi,d⟩|⟨i,hi,y,d,v⟩)
  · exact .inr ⟨i,hi,a,d,ab⟩
  obtain ⟨j,hj,e⟩ := (D01_09e1.omega h).1.2 i hi
  obtain ⟨z,u⟩ := twiceExists h fam hx hj
  obtain ⟨r,s,w,f,g⟩ := predDouble h hi e u
  obtain rfl := uniqueDouble h hi d w
  obtain rfl := succEq (zf h) v f
  obtain rfl := succEq (zf h) ab g
  exact .inl ⟨j,hj,u⟩
end

private theorem linkAncestor (h : assumptions W P A) (g : graphOn W.r t P.ω)
    (hb : W.r b P.ω) (lt : W.r a b) (l : Link W.r t a b) : Ancestor W.r P.ω t a b := by
  have node (i) (hi : W.r i P.ω) : Node W.r P.ω t i := by
    refine ⟨hi,?_⟩
    rcases (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ hi |>.2.2.1 with z|⟨j,hj,e⟩
    · exact .inl z
    obtain ⟨y,v⟩ := (g.1.2 j hj).exists
    exact .inr ⟨j,y,e,v⟩
  exact ⟨node _ (below h hb lt),node _ hb,.inl lt,fun _ v r => r _ _ v (.inr rfl) l⟩

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
include h fam hx Dg

private theorem parents (o : OddIndex W P i b) :
    (i = W.num 0 → Link W.r t (W.num 0) b) ∧
    (i ≠ W.num 0 → ∃ j a k l u v, OddIndex W P j a ∧ W.r j i ∧ Link W.r t a b ∧
      graphValue W.r T i u ∧ graphValue W.r T j v ∧ Omega.finiteSeq W.r P.ω k u ∧
      Next W.r l k ∧ cut W.r u l v) ∧
    ∀ e, Next W.r b e →
      (i = W.num 0 → Link W.r t b e) ∧ (i ≠ W.num 0 → ∀ a, Twice W i a → Link W.r t a e) := by
  obtain ⟨n,hn,inn⟩ := (D01_09e1.omega h).1.2 _ o.1
  obtain ⟨s,c,a,row⟩ := rows h fam hx hn
  have sub := (Dg.sub _ _ _ _ row).2
  obtain ⟨q,G,en⟩ := row.2
  have hist := (fam.valid _ _ _ _ _ _ en).2.2.2.2.2.2.2.2 i ((inn _).mpr (.inr rfl))
  obtain ⟨z,b',e,k,v,u,g,_,_,_,_,_,_,κ,ρ,f,d,zb,_,pos,_,_,_,_,_,_,_,br,_,
    ⟨p,act,p0,pp⟩,_⟩ := hist
  have hi := o.1
  obtain rfl := oddUnique h o ⟨hi,z,d,zb⟩
  have move : ∀ j p, Parent W.r c j p → Parent W.r t j p := by
    rintro j p (⟨⟨w,r,hw⟩,eq⟩|⟨l,m,f,x,y,z,r,w⟩)
    · exact .inl ⟨⟨w,gvSub sub r,hw⟩,eq⟩
    · exact .inr ⟨l,m,f,x,y,z,gvSub sub r,w⟩
  refine ⟨fun eq => ⟨_,zb,move _ _ (.inl ⟨(br.1 eq).1,?_⟩)⟩,?_,?_⟩
  · subst i
    exact (doubleZero d).symm
  · intro ne
    obtain ⟨j,l,a',_,_,⟨ji,lk,⟨w,vw,cw⟩,r,dr,ra⟩,pa,_⟩ := br.2 ne
    exact ⟨j,a',k,l,u,w,⟨below h hi ji,r,dr,ra⟩,ji,⟨z,zb,move _ _ pa⟩,
      pos.1,vw,pos.2.1,lk,cw⟩
  · intro e be
    have pr := move b p (.inr ⟨κ,ρ,f,act⟩)
    constructor
    · intro eq
      exact ⟨b,be,p0 eq ▸ pr⟩
    · intro ne a da
      obtain rfl := uniqueDouble h hi d da
      exact ⟨b,be,pp ne ▸ pr⟩

private theorem oneLink : Link W.r t (W.num 0) (W.num 1) :=
  (parents h fam hx Dg (oneOdd h fam hx)).1 rfl

omit Dg in
private theorem pureRow (d : Pure W P a) :
    ∃ n s c, Row W F x n s c a := by
  obtain ⟨n,hn,u⟩ := d
  obtain ⟨s,c,b,r⟩ := rows h fam hx hn
  obtain rfl := uniqueDouble h hn u (rowInfo fam r).2.1
  exact ⟨_,_,_,r⟩

omit [Nonempty M] h hx in
private theorem rowMap {v d} (r : Row W F x n s c a) (u : Row W F x m v d b)
    (sv : setIncl W.r s v) : Ancestor W.r P.ω t a b ∧
    ∀ y, y ∈ N s → ∀ z, Map W.r P.ω t a b y z ↔ z = J s v y := by
  obtain ⟨_,_,er⟩ := r.2
  obtain ⟨_,_,eu⟩ := u.2
  obtain ⟨anc,maps⟩ := fam.maps _ _ _ _ _ _ _ _ _ _ _ _ er eu sv
  have st := ((Dg.stable _ _ _ _ u).1 b (.inr rfl)).2.2 a anc.2.2.1
  refine ⟨st.1.mp anc,?_⟩
  intro y hy z
  have w := maps y hy
  have dy : InternalIteration.Domain W.r P.ω d a y := by
    obtain ⟨_,_,_,_,_,vy,_,dom,_⟩ := w
    exact dom a y vy
  have unique := ((rowInfo fam u).2.2.2.evaluated b anc.2.1).total a b (.inr rfl) anc y dy
  exact (st.2 y z).symm.trans ⟨fun p => unique.unique p w,fun e => e.symm ▸ w⟩

private theorem pureAncestor (u : Pure W P a) (v : Pure W P b) (le : Le W.r a b) :
    Ancestor W.r P.ω t a b := by
  obtain ⟨n,s,c,r⟩ := pureRow h fam hx u
  obtain ⟨m,w,d,p⟩ := pureRow h fam hx v
  have f := rowInfo fam r
  have g := rowInfo fam p
  have nm := reflectDouble h f.1 g.1 f.2.2.1.1 f.2.1 g.2.1 le
  exact (rowMap fam Dg r p (segSub (zf h) hx.1 r.1 p.1 (inside h g.1 nm))).1
end

private theorem pureNat (h : assumptions W P A) (p : Pure W P a) : W.r a P.ω := by
  obtain ⟨_,hn,d⟩ := p
  exact (twiceBound h hn d).1

private theorem pos (h : assumptions W P A) (hi : W.r i P.ω) (ne : i ≠ W.num 0) :
    W.r (W.num 0) i := by
  rcases cmp h (zeroNat h) hi with (lt|eq)|gt
  · exact lt
  · exact (ne eq.symm).elim
  · exact (W.zero i gt).elim

private theorem transAnc (h : assumptions W P A) (u : Ancestor W.r P.ω t i j)
    (v : Ancestor W.r P.ω t j k) : Ancestor W.r P.ω t i k := by
  have le {a b} (ab : Le W.r a j) (bj : Le W.r j b) (hb : W.r b P.ω) : Le W.r a b := by
    rcases ab with e|rfl
    · exact .inl (inside h hb bj _ e)
    · exact bj
  exact ⟨u.1,v.2.1,le u.2.2.1 v.2.2.1 v.2.1.1,fun S sk cl =>
    u.2.2.2 S (v.2.2.2 S sk cl) fun _ _ sn nj => cl _ _ sn (le nj v.2.2.1 v.2.1.1)⟩

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
    {B C : M}
include h fam hx Dg

private theorem evenClosed (e : Even W P B) (hb : W.r b B) (l : Link W.r t a b) :
    W.r a B := by
  have g := Dg.tree.2.1
  apply (e a).mpr
  rcases (e b).mp hb with rfl|⟨i,hi,d⟩
  · rw [linkEq (zf h) g l (oneLink h fam hx Dg)]
    exact .inr ⟨_,zeroNat h,zeroTwice h fam hx⟩
  rcases (omegaOrder W.r (zf h) _ (D01_09e1.omega h)).2 _ hi |>.2.2.1 with z|⟨j,hj,ji⟩
  · obtain rfl : i = W.num 0 := setExt (zf h) fun a => iff_of_false (z a) (W.zero a)
    obtain rfl := doubleZero d
    obtain ⟨u,r,_⟩ := l
    exact (W.zero u ((r u).mpr (.inr rfl))).elim
  obtain ⟨v,w,p,vw,wb⟩ := predDouble h hj ji d
  have o : OddIndex W P j w := ⟨hj,v,p,vw⟩
  have par := (parents h fam hx Dg o).2.2 b wb
  by_cases eq : j = W.num 0
  · subst j
    exact .inl ((linkEq (zf h) g l (par.1 rfl)).trans (oddUnique h o (oneOdd h fam hx)))
  · rw [linkEq (zf h) g l (par.2 eq v p)]
    exact .inr ⟨_,hj,p⟩

private theorem oneBefore (p : Pure W P b) (ne : b ≠ W.num 0) :
    Ancestor W.r P.ω t (W.num 1) b := by
  obtain ⟨i,hi,d⟩ := p
  have nz : i ≠ W.num 0 := by rintro rfl; exact ne (doubleZero d)
  have hi' := pos h hi nz
  have h1 := succNat h (zeroNat h) (W.succ 0)
  obtain ⟨a,u⟩ := twiceExists h fam hx h1
  obtain ⟨x',y',w,e,f⟩ := predDouble h (zeroNat h) (W.succ 0) u
  obtain rfl := doubleZero w
  obtain rfl := succEq (zf h) e (W.succ 0)
  have l := ((parents h fam hx Dg (oneOdd h fam hx)).2.2 a f).1 rfl
  have ha := (twiceBound h h1 u).1
  have anc := linkAncestor h Dg.tree.2.1 ha ((f _).mpr (.inr rfl)) l
  rcases cmp h h1 hi with (lt|eq)|gt
  · exact transAnc h anc (pureAncestor h fam hx Dg ⟨_,h1,u⟩ ⟨_,hi,d⟩
      (.inl (strictDouble h hi (twiceBound h hi d).1 d lt u)))
  · subst i
    rwa [← uniqueDouble h hi u d]
  · rcases (W.succ 0 _).mp gt with k|k
    · exact (W.zero _ k).elim
    · exact (nz k).elim

private theorem evenCofinal (e : Even W P B) : Cofinal W.r P.ω t B := by
  have h1 := succNat h (zeroNat h) (W.succ 0)
  have sub : setIncl W.r B P.ω := by
    intro i hi
    rcases (e i).mp hi with rfl|p
    · exact h1
    · exact pureNat h p
  have step := linkAncestor h Dg.tree.2.1 h1 (numMem W (show 0 < 1 by decide))
    (oneLink h fam hx Dg)
  have cmp1 {i} (p : Pure W P i) :
      Ancestor W.r P.ω t (W.num 1) i ∨ Ancestor W.r P.ω t i (W.num 1) := by
    by_cases eq : i = W.num 0
    · subst i; exact .inr step
    · exact .inl (oneBefore h fam hx Dg p eq)
  refine ⟨sub,⟨_,W.zero,(e _).mpr (.inr ⟨_,zeroNat h,zeroTwice h fam hx⟩)⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,_,a,r,lt⟩ := cover h fam hx hi
    have v := rowInfo fam r
    exact ⟨a,(e _).mpr (.inr ⟨_,v.1,v.2.1⟩),lt⟩
  · intro i j hi hj
    rcases (e i).mp hi with rfl|p <;> rcases (e j).mp hj with rfl|q
    · exact .inl ⟨step.2.1,step.2.1,.inr rfl,fun _ a _ => a⟩
    · exact cmp1 q
    · exact (cmp1 p).symm
    rcases cmp h (sub i hi) (sub j hj) with le|lt
    · exact .inl (pureAncestor h fam hx Dg p q le)
    · exact .inr (pureAncestor h fam hx Dg q p (.inl lt))
  · exact fun _ _ hj anc => anc.2.2.2 B hj fun _ _ hn _ => evenClosed h fam hx Dg e hn
end

private def Path (W : World M) (P : Data M) (T u a : M) :=
  a = W.num 0 ∨ ∃ i v, OddIndex W P i a ∧ graphValue W.r T i v ∧ setIncl W.r v u

private def OnLine (W : World M) (P : Data M) (C i : M) :=
  ∃ a, OddIndex W P i a ∧ W.r a C

private theorem lineD {α : Type} (P : Data M) (C : M) (i : α) :
    D W.r (fun s => OnLine W P C (s i)) :=
  D.ex ((oddD P (some i) none).and (dparam none C))

omit [Nonempty M] in
private theorem lineNat {C : M} (v : OnLine W P C i) : W.r i P.ω := by
  obtain ⟨_,p,_⟩ := v
  exact p.1

omit [Nonempty M] in
private theorem noZero (o : OddIndex W P i a) : a ≠ W.num 0 := by
  obtain ⟨_,x,_,v⟩ := o
  rintro rfl
  exact W.zero x ((v _).mpr (.inr rfl))

omit [Nonempty M] in
private theorem noLink (u : Link W.r t a (W.num 0)) : False := by
  obtain ⟨i,e,_⟩ := u
  exact W.zero i ((e _).mpr (.inr rfl))

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
    (ls : listing W P T) {B C : M}
include h fam hx Dg ls

-- For a fixed string, the indices of its restrictions together with zero form a predecessor-closed set.
private theorem oddAnc (o : OddIndex W P j b) (v : graphValue W.r T j y)
    (anc : Ancestor W.r P.ω t a b) : Path W P T y a := by
  have dp : D W.r (fun s : Unit → M => Path W P T y (s ())) := by
    unfold Path setIncl
    repeat' first | refine oddD _ _ _ | refine dgraph _ _ _ | refine dparam _ _
                  | refine D.mem _ _ _ | refine teq _ (tconst _) | apply dor | apply D.ex
                  | apply D.all | apply D.imp | apply D.and
  obtain ⟨S,r⟩ := TypeArchive.cutSet (zf h) P.ω dp
  have sb := (r b).mpr ⟨oddNat h o,
    Or.inr ⟨j,y,o,v,fun _ => id⟩⟩
  suffices W.r a S from ((r a).mp this).2
  apply anc.2.2.2 S sb
  intro d n sn _ l
  apply (r d).mpr
  rcases ((r _).mp sn).2 with rfl|⟨i,u,p,w,sub⟩
  · exact (noLink l).elim
  have e := parents h fam hx Dg p
  by_cases eq : i = W.num 0
  · rw [linkEq (zf h) Dg.tree.2.1 l (e.1 eq)]
    exact ⟨zeroNat h,.inl rfl⟩
  obtain ⟨k,a',_,_,u',z,q,_,l',w',vz,_,_,cut'⟩ := e.2.1 eq
  obtain rfl := vals ls.1 w w'
  rw [linkEq (zf h) Dg.tree.2.1 l l']
  exact ⟨oddNat h q,.inr ⟨k,z,q,vz,fun _ hz => sub _ (cut'.2 _ hz)⟩⟩

private theorem splitLines (e : Even W P B) (co : Cofinal W.r P.ω t C) :
    C = B ∨ ∀ a, W.r a C → a = W.num 0 ∨ ∃ i, OddIndex W P i a := by
  by_cases ex : ∃ a, W.r a C ∧ Pure W P a ∧ a ≠ W.num 0
  · left
    obtain ⟨a,ha,p,ne⟩ := ex
    have ce := evenCofinal h fam hx Dg e
    have ab := (e a).mpr (.inr p)
    have sub : setIncl W.r C B := by
      intro b hb
      rcases co.2.2.2.1 b a hb ha with u|v
      · exact ce.2.2.2.2 _ _ ab u
      rcases parity h fam hx (co.1 _ hb) with q|⟨j,o⟩
      · exact (e b).mpr (.inr q)
      obtain ⟨y,w⟩ := (ls.1.1.2 j o.1).exists
      rcases oddAnc h fam hx Dg ls o w v with eq|⟨_,_,f,_⟩
      · exact (ne eq).elim
      · exact (disjointLines h f p).elim
    apply setExt (zf h)
    intro b
    refine ⟨sub b,?_⟩
    intro hb
    obtain ⟨d,hd,lt⟩ := co.2.2.1 _ (ce.1 b hb)
    rcases ce.2.2.2.1 b d hb (sub d hd) with u|v
    · exact co.2.2.2.2 _ _ hd u
    · exact (irrefl h (ce.1 _ hb) (inside h (ce.1 _ hb) v.2.2.1 _ lt)).elim
  right
  intro a ha
  rcases parity h fam hx (co.1 _ ha) with q|u
  · exact .inl (Classical.byContradiction fun ne => ex ⟨a,ha,q,ne⟩)
  · exact .inr u

variable (co : Cofinal W.r P.ω t C)
include co
private theorem lineIncl {x' : M} (p : OnLine W P C i) (q : OnLine W P C j) (lt : W.r i j)
    (u : graphValue W.r T i x') (v : graphValue W.r T j y) : setIncl W.r x' y := by
  obtain ⟨a,o,ha⟩ := p
  obtain ⟨b,r,hb⟩ := q
  rcases co.2.2.2.1 _ _ ha hb with anc|bad
  · rcases oddAnc h fam hx Dg ls r v anc with eq|⟨l,z,w,g,sub⟩
    · exact (noZero o eq).elim
    obtain rfl := oddInject h o w
    rwa [vals ls.1 u g]
  · exact (irrefl h (oddNat h o) (inside h (oddNat h o) bad.2.2.1 _ (oddStrict h o r lt))).elim
end

private def Level (W : World M) (P : Data M) (T C k i : M) :=
  OnLine W P C i ∧ ∃ u, graphValue W.r T i u ∧ Omega.finiteSeq W.r P.ω k u

private theorem levelD (P : Data M) (T C : M) : Def₂ W.r (Level W P T C) := by
  intro α k i
  exact (lineD P C i).and (D.ex ((dgraph T (some i) none).and (dSeq _ (some k) none)))

omit [Nonempty M] in
private theorem domIncl (g : graphOn W.r s i) (f : graphOn W.r t j)
    (sub : setIncl W.r s t) : setIncl W.r i j := by
  intro x hx
  obtain ⟨y,v⟩ := (g.1.2 _ hx).exists
  exact (f.1.1 x).mpr ⟨y,gvSub sub v⟩

private theorem minNat (h : assumptions W P A) (p : M → Prop)
    (dp : D W.r (fun s : Unit → M => p (s ()))) (hi : W.r i P.ω) (pi : p i) :
    ∃ j, p j ∧ ∀ k, W.r k j → ¬ p k := by
  obtain ⟨S,r⟩ := TypeArchive.cutSet (zf h) P.ω (P := p) dp
  obtain ⟨j,hj,minimal⟩ := (foundationSemantics W.r).mp
    (zf h _ ((memZF _).mpr (by simp))) S ⟨i,(r i).mpr ⟨hi,pi⟩⟩
  have v := (r j).mp hj
  exact ⟨j,v.2,fun k kj pk => minimal k kj ((r k).mpr ⟨below h v.1 kj,pk⟩)⟩

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
    (ls : listing W P T) {C : M} (co : Cofinal W.r P.ω t C)
    (odd : ∀ a, W.r a C → a = W.num 0 ∨ ∃ i, OddIndex W P i a)
include h fam hx Dg co

private theorem earlier (q : OnLine W P C i) (ne : i ≠ W.num 0) :
    ∃ j k l u v, OnLine W P C j ∧ W.r j i ∧ graphValue W.r T i u ∧ graphValue W.r T j v ∧
      Omega.finiteSeq W.r P.ω k u ∧ Next W.r l k ∧ cut W.r u l v := by
  obtain ⟨a,o,ha⟩ := q
  obtain ⟨j,b,k,l,u,v,r,lt,e,w,z,sq,n,c⟩ := (parents h fam hx Dg o).2.1 ne
  have anc := linkAncestor h Dg.tree.2.1 (oddNat h o) (oddStrict h r o lt) e
  exact ⟨j,k,l,u,v,⟨b,r,co.2.2.2.2 _ _ ha anc⟩,lt,w,z,sq,n,c⟩

include ls
private theorem levelLt (p : Level W P T C k i) (q : Level W P T C m j)
    (lt : W.r i j) : W.r k m := by
  obtain ⟨l,u,w,f⟩ := p
  obtain ⟨r,v,z,g⟩ := q
  have sub := lineIncl h fam hx Dg ls co l r lt w z
  obtain ⟨a,ha,sq,_⟩ := ls.2.2.2 _ _ w
  obtain rfl := graphDomain (zf h) f.1 sq.1
  obtain ⟨b,hb,sq',_⟩ := ls.2.2.2 _ _ z
  obtain rfl := graphDomain (zf h) g.1 sq'.1
  rcases cmp h ha hb with (e|e)|e
  · exact e
  · subst m
    have uv := cutEq (zf h) g.1 (k := k) (u := u) (v := v) ⟨f.1,sub⟩ ⟨g.1,fun _ => id⟩
    subst v
    obtain rfl := (ls.2.2.1 u ⟨_,ha,f⟩).unique w z
    exact (irrefl h (lineNat l) lt).elim
  · exact (irrefl h hb (domIncl f.1 g.1 sub _ e)).elim

private theorem levelUnique (p : Level W P T C k i) (q : Level W P T C k j)
    (hk : W.r k P.ω) : i = j := by
  rcases cmp h (lineNat p.1) (lineNat q.1) with (lt|eq)|gt
  · exact (irrefl h hk (levelLt h fam hx Dg ls co p q lt)).elim
  · exact eq
  · exact (irrefl h hk (levelLt h fam hx Dg ls co q p gt)).elim

include odd
omit Dg ls in
private theorem lineAbove (hi : W.r i P.ω) : ∃ j, OnLine W P C j ∧ W.r i j := by
  obtain ⟨a,o⟩ := oddExists h fam hx hi
  obtain ⟨b,hb,ab⟩ := co.2.2.1 a (oddNat h o)
  rcases odd _ hb with rfl|⟨j,p⟩
  · exact (W.zero _ ab).elim
  refine ⟨j,⟨b,p,hb⟩,?_⟩
  rcases cmp h p.1 hi with (lt|eq)|gt
  · exact (irrefl h (oddNat h o) (inside h (oddNat h o) (.inl (oddStrict h p o lt)) _ ab)).elim
  · subst j
    obtain rfl := oddUnique h o p
    exact (irrefl h (oddNat h o) ab).elim
  · exact gt

private theorem levelZero : Level W P T C (W.num 0) (W.num 0) := by
  obtain ⟨j,q,_⟩ := lineAbove h fam hx co odd (zeroNat h)
  obtain ⟨i,p,minimal⟩ := minNat h _ (lineD P C ()) (lineNat q) q
  suffices i = W.num 0 by subst i; exact ⟨p,_,ls.2.1,emptySeq _⟩
  by_contra ne
  obtain ⟨k,_,_,_,_,r,lt,_⟩ := earlier h fam hx Dg co p ne
  exact minimal k lt r

-- The least later index on the line has the current index as parent. This gives the successor step for internal induction on lengths.
private theorem levelTotal (hk : W.r k P.ω) : ∃! i, Level W P T C k i := by
  let p := fun k => ∃ i, Level W P T C k i
  have dp : D W.r (fun s : Unit → M => p (s ())) := D.ex (levelD P T C (some ()) none)
  suffices p k by
    obtain ⟨i,r⟩ := this
    exact ⟨i,r,fun _ w => levelUnique h fam hx Dg ls co w r hk⟩
  refine indNat h p dp ⟨_,levelZero h fam hx Dg ls co odd⟩ ?_ k hk
  rintro m n hm mn ⟨i,q⟩
  obtain ⟨j,r,lt⟩ := lineAbove h fam hx co odd (lineNat q.1)
  obtain ⟨b,⟨v,ib⟩,minimal⟩ := minNat h (fun b => OnLine W P C b ∧ W.r i b)
    ((lineD P C ()).and (dLeft i ())) (lineNat r) ⟨r,lt⟩
  obtain ⟨a,l,k',u,w,pa,ab,vu,vw,su,kl,cw⟩ := earlier h fam hx Dg co v
    (by rintro rfl; exact W.zero _ ib)
  have le : Le W.r a i := (cmp h (lineNat pa) (lineNat q.1)).resolve_right
    (fun ia => minimal a ab ⟨pa,ia⟩)
  have lb : Level W P T C l b := ⟨v,_,vu,su⟩
  have ml := levelLt h fam hx Dg ls co q lb ib
  have eq : a = i := by
    rcases le with ai|eq
    · have la : Level W P T C k' a := ⟨pa,w,vw,cw.1,fun _ _ g => su.2 _ _ (gvSub cw.2 g)⟩
      have lt := levelLt h fam hx Dg ls co la q ai
      rcases (kl m).mp ml with e|e
      · exact (irrefl h hm (inside h hm (.inl lt) _ e)).elim
      · subst k'; exact (irrefl h hm lt).elim
    · exact eq
  subst a
  obtain ⟨z,vz,sz⟩ := q.2
  obtain rfl := vals ls.1 vw vz
  obtain rfl := graphDomain (zf h) sz.1 cw.1
  obtain rfl := succEq (zf h) mn kl
  exact ⟨b,lb⟩
end

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
    (ls : listing W P T) {C : M} (co : Cofinal W.r P.ω t C)
    (odd : ∀ a, W.r a C → a = W.num 0 ∨ ∃ i, OddIndex W P i a)
include h fam hx Dg ls co odd

-- Take the graph of all digit values read on the line. Comparability makes this functional.
private theorem oddReal :
    ∃ y, Omega.finiteSeq W.r P.ω P.ω y ∧
      ∀ i u, OnLine W P C i → graphValue W.r T i u → setIncl W.r u y := by
  let r := fun j z => ∃ i u, OnLine W P C i ∧ graphValue W.r T i u ∧ graphValue W.r u j z
  have dr : Def₂ W.r r := by
    intro α j z
    unfold r
    repeat' first | refine lineD _ _ _ | refine dgraph _ _ _ | refine graphD _ _ _ _
                  | apply D.and | apply D.ex
  have total (j) (hj : W.r j P.ω) : ∃! z, r j z := by
    obtain ⟨k,hk,jk⟩ := (D01_09e1.omega h).1.2 _ hj
    obtain ⟨i,⟨p,u,w,su⟩,_⟩ := levelTotal h fam hx Dg ls co odd hk
    obtain ⟨z,g⟩ := (su.1.1.2 _ ((jk _).mpr (.inr rfl))).exists
    refine ⟨z,⟨_,_,p,w,g⟩,?_⟩
    rintro y ⟨l,v,q,e,f⟩
    obtain ⟨_,_,sv,_⟩ := ls.2.2.2 _ _ e
    rcases cmp h (lineNat p) (lineNat q) with (lt|eq)|gt
    · exact vals sv.1 f (gvSub (lineIncl h fam hx Dg ls co p q lt w e) g)
    · subst l
      obtain rfl := vals ls.1 w e
      exact vals su.1 f g
    · exact vals su.1 (gvSub (lineIncl h fam hx Dg ls co q p gt e w) f) g
  obtain ⟨y,g,e⟩ := graphOf (zf h) _ r dr total
  refine ⟨y,⟨g,?_⟩,?_⟩
  · intro j z v
    obtain ⟨_,_,_,_,w,u⟩ := (e j z).mp v
    obtain ⟨_,_,sv,_⟩ := ls.2.2.2 _ _ w
    exact sv.2 _ _ u
  · intro i u p w
    obtain ⟨k,hk,su,_⟩ := ls.2.2.2 _ _ w
    exact graphSub (zf h) su.1 fun j hj z v => (e j z).mpr ⟨below h hk hj,_,_,p,w,v⟩

private theorem oddBranch : ∃ f y, Odd W P T C f y := by
  obtain ⟨f,g,e⟩ := graphOf (zf h) P.ω (Level W P T C) (levelD P T C)
    (fun _ => levelTotal h fam hx Dg ls co odd)
  obtain ⟨y,sy,sub⟩ := oddReal h fam hx Dg ls co odd
  have cut' {i n u} (v : graphValue W.r f i n) (w : graphValue W.r T n u) : cut W.r y i u := by
    obtain ⟨_,p,z,w',sq⟩ := (e _ _).mp v
    obtain rfl := vals ls.1 w' w
    exact ⟨sq.1,sub _ _ p w⟩
  have start := (e _ _).mpr ⟨zeroNat h,levelZero h fam hx Dg ls co odd⟩
  refine ⟨f,y,⟨g,fun _ _ v => lineNat ((e _ _).mp v).2.1⟩,start,?_,?_,?_,sy,?_,?_⟩
  · intro i j m n ij v w
    obtain ⟨hi,p⟩ := (e _ _).mp v
    obtain ⟨hj,q⟩ := (e _ _).mp w
    rcases cmp h (lineNat p.1) (lineNat q.1) with (lt|eq)|gt
    · exact lt
    · subst n
      obtain ⟨u,vu,su⟩ := p.2
      obtain ⟨z,vz,sz⟩ := q.2
      obtain rfl := vals ls.1 vu vz
      obtain rfl := graphDomain (zf h) su.1 sz.1
      exact (irrefl h hi ij).elim
    · exact (irrefl h hj (inside h hj (.inl ij) _ (levelLt h fam hx Dg ls co q p gt))).elim
  · intro b
    constructor
    · intro hb
      rcases odd _ hb with rfl|⟨n,o⟩
      · exact .inl rfl
      obtain ⟨u,vu⟩ := (ls.1.1.2 n o.1).exists
      obtain ⟨i,hi,su,_⟩ := ls.2.2.2 _ _ vu
      obtain ⟨a,d,r⟩ := o.2
      exact .inr ⟨i,n,a,(e _ _).mpr ⟨hi,⟨b,o,hb⟩,u,vu,su⟩,d,r⟩
    · rintro (rfl|⟨i,n,a,v,d,r⟩)
      · obtain ⟨z,hz,hc⟩ := co.2.1
        rwa [← show z = W.num 0 from setExt (zf h) fun x => iff_of_false (hz x) (W.zero x)]
      have p := ((e _ _).mp v).2.1
      obtain ⟨z,o,hc⟩ := p
      rwa [← oddUnique h o ⟨o.1,a,d,r⟩]
  · intro i j m n ij v w
    obtain ⟨hi,p⟩ := (e _ _).mp v
    obtain ⟨hj,q⟩ := (e _ _).mp w
    have ne : n ≠ W.num 0 := by
      rintro rfl
      obtain ⟨u,vu,su⟩ := q.2
      obtain rfl := vals ls.1 vu ls.2.1
      have z := graphDomain (zf h) su.1 (emptySeq (W := W) P.ω).1
      exact W.zero i (z ▸ (ij i).mpr (.inr rfl))
    obtain ⟨a,k,l,u,z,pa,_,vu,vz,su,lk,cz⟩ := earlier h fam hx Dg co q.1 ne
    obtain ⟨u',w',sq⟩ := q.2
    obtain rfl := vals ls.1 vu w'
    obtain rfl := graphDomain (zf h) sq.1 su.1
    obtain rfl := uniquePred (zf h) ij lk
    have va := (e i a).mpr ⟨hi,pa,z,vz,cz.1,fun _ _ r => su.2 _ _ (gvSub cz.2 r)⟩
    obtain rfl := vals g v va
    exact ⟨_,_,vu,vz,cz⟩
  · intro i n v
    obtain ⟨_,_,u,w,sq⟩ := (e _ _).mp v
    exact ⟨u,w,sq,cut' v w⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i,hi,w,p⟩ := sy.1.2 z hz
      obtain ⟨j,hj,ij⟩ := (D01_09e1.omega h).1.2 i hi
      obtain ⟨n,v⟩ := (g.1.2 j hj).exists
      obtain ⟨u,q⟩ := (ls.1.1.2 _ (lineNat ((e _ _).mp v).2.1)).exists
      obtain ⟨l,hl,r⟩ := segVal (zf h) sy.1 (cut' v q) ((ij _).mpr (.inr rfl))
        (show graphValue W.r y i w from ⟨z,hz,p⟩)
      exact ⟨j,n,u,v,q,((pairExists W.r (zf h) _ _).unique r p) ▸ hl⟩
    · rintro ⟨i,n,u,v,q,hz⟩
      exact (cut' v q).2 z hz
end

private def Corresponds (W : World M) (P : Data M) (x s a : M) :=
  ∃ n, W.r n P.ω ∧ cut W.r x n s ∧ Twice W n a

private theorem corrD (P : Data M) (x : M) : Def₂ W.r (Corresponds W P x) := by
  intro α i j
  apply D.ex
  refine (dparam none P.ω).and (D.and ?_ (doubleD none (some j)))
  exact (dCut none (some none) (some (some i))).sub (fun i => i.elim (.inr x) Sum.inl)

omit [Nonempty M] in
private theorem corrPure (p : Corresponds W P x s a) : Pure W P a := by
  obtain ⟨n,hn,_,d⟩ := p
  exact ⟨n,hn,d⟩

private theorem corrRight (h : assumptions W P A) (p : Corresponds W P x s a)
    (q : Corresponds W P x s b) : a = b := by
  obtain ⟨n,hn,r,d⟩ := p
  obtain ⟨m,_,v,e⟩ := q
  obtain rfl := graphDomain (zf h) r.1 v.1
  exact uniqueDouble h hn d e

private theorem corrSub (h : assumptions W P A) (hx : Omega.finiteSeq W.r P.X P.ω x)
    (p : Corresponds W P x s a) (q : Corresponds W P x t b)
    (ab : Le W.r a b) : setIncl W.r s t := by
  obtain ⟨n,hn,r,d⟩ := p
  obtain ⟨m,hm,v,e⟩ := q
  exact segSub (zf h) hx.1 r v (inside h hm (reflectDouble h hn hm (twiceBound h hn d).1 d e ab))

private theorem corrLeft (h : assumptions W P A) (hx : Omega.finiteSeq W.r P.X P.ω x)
    (p : Corresponds W P x s a) (q : Corresponds W P x t a) : s = t :=
  setExt (zf h) fun i => ⟨corrSub h hx p q (.inr rfl) i,corrSub h hx q p (.inr rfl) i⟩

private theorem corrOfPure (h : assumptions W P A) (hx : Omega.finiteSeq W.r P.X P.ω x)
    (p : Pure W P a) : ∃ s, Corresponds W P x s a := by
  obtain ⟨n,hn,d⟩ := p
  obtain ⟨s,r,_⟩ := getSeg h hx hn
  exact ⟨s,n,hn,r,d⟩

private theorem tagEq (Z : modelsZF W.r) (g : graphOn W.r F n) (v : Tag W.r F i a y)
    (w : Tag W.r F i b z) : a = b ∧ y = z := by
  obtain ⟨p,u,r⟩ := v
  obtain ⟨q,l,s⟩ := w
  exact (pairEquality W.r Z _ _ _ _ _ _ r s).mp (vals g u l)

/-- Recode the stage coordinate of each tagged element by Replacement. -/
private theorem recode (Z : modelsZF W.r) (g : graphOn W.r F n)
    (r : M → M → Prop) (dr : Def₂ W.r r)
    (unique : ∀ {a b c}, r a b → r a c → b = c)
    (total : ∀ i, W.r i n → ∃ a b y, Tag W.r F i a y ∧ r a b) :
    ∃ G, graphOn W.r G n ∧ ∀ i a b y, Tag W.r F i a y → r a b → Tag W.r G i b y := by
  let p := fun i z => ∃ w a b y, graphValue W.r F i w ∧ kuratowski W.r a y w ∧
    r a b ∧ kuratowski W.r b y z
  have dp : Def₂ W.r p := by
    intro α i z
    unfold p
    repeat' first | refine dgraph _ _ _ | refine dKur _ _ _ | refine dr _ _
                  | apply D.and | apply D.ex
  have tot (i) (hi : W.r i n) : ∃! z, p i z := by
    obtain ⟨a,b,y,⟨w,v,q⟩,e⟩ := total i hi
    refine ⟨W.pair b y,⟨w,a,b,y,v,q,e,W.pairs _ _⟩,?_⟩
    rintro z ⟨u,c,d,x,l,s,t,hz⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality W.r Z _ _ _ _ _ _ q s).mp (vals g v l)
    obtain rfl := unique e t
    exact (pairExists W.r Z _ _).unique hz (W.pairs _ _)
  obtain ⟨G,hg,e⟩ := graphOf Z _ p dp tot
  refine ⟨G,hg,?_⟩
  rintro i a b y ⟨w,v,q⟩ r
  exact ⟨_,(e _ _).mpr ⟨(g.1.1 i).mpr ⟨w,v⟩,w,a,b,y,v,q,r,W.pairs _ _⟩,W.pairs _ _⟩

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
include h fam hx

private theorem corrOfCut (hn : W.r n P.ω) (r : cut W.r x n s) :
    ∃ a, Corresponds W P x s a := by
  obtain ⟨a,d⟩ := twiceExists h fam hx hn
  exact ⟨a,n,hn,r,d⟩

private theorem corrRow (p : Corresponds W P x s a) : ∃ n c, Row W F x n s c a := by
  obtain ⟨n,hn,r,d⟩ := p
  obtain ⟨u,c,b,v⟩ := rows h fam hx hn
  obtain rfl := cutEq (zf h) hx.1 r v.1
  obtain rfl := uniqueDouble h hn d (rowInfo fam v).2.1
  exact ⟨n,c,v⟩

include Dg
private theorem corrDom (p : Corresponds W P x s a) :
    y ∈ N s ↔ InternalIteration.Domain W.r P.ω t a y := by
  obtain ⟨n,c,r⟩ := corrRow h fam hx p
  obtain ⟨_,_,e⟩ := r.2
  rw [fam.models _ _ _ _ _ _ e]
  exact ((Dg.stable _ _ _ _ r).1 _ (.inr rfl)).1 y

private theorem corrMap {v} (p : Corresponds W P x s a) (q : Corresponds W P x v b)
    (sub : setIncl W.r s v) (hy : y ∈ N s) :
    Map W.r P.ω t a b y z ↔ z = J s v y := by
  obtain ⟨_,_,r⟩ := corrRow h fam hx p
  obtain ⟨_,_,w⟩ := corrRow h fam hx q
  exact (rowMap fam Dg r w sub).2 y hy z
end

section
variable (h : assumptions W P A) (fam : InternalPrefixes.Family W P T L R Γ F N J)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (Dg : Diagram W P F x t)
    {U : M} (hu : ∀ a, W.r a U ↔ W.r a P.ω ∧ Pure W P a)
include h fam hx Dg hu

-- Convert a descent on the pure even indices to a descent tagged by prefixes.
private theorem prefixDescent (bad : Bad W.r P.ω t U) : ¬ limitWF W.r P.ω x N J := by
  obtain ⟨d,g,valid,step⟩ := bad
  have tot (i) (hi : W.r i P.ω) :
      ∃ a s y, Tag W.r d i a y ∧ Corresponds W P x s a := by
    obtain ⟨a,y,v,au,_⟩ := valid i hi
    obtain ⟨s,p⟩ := corrOfPure h hx ((hu _).mp au).2
    exact ⟨_,_,_,v,p⟩
  obtain ⟨f,gf,e⟩ := recode (zf h) g (fun a s => Corresponds W P x s a)
    (fun i j => corrD P x j i) (fun p q => corrLeft h hx p q) tot
  have read (i) (hi : W.r i P.ω) :
      ∃ a s y, Tag W.r d i a y ∧ Corresponds W P x s a ∧ Tag W.r f i s y ∧ y ∈ N s := by
    obtain ⟨a,y,v,au,dy⟩ := valid i hi
    obtain ⟨s,p⟩ := corrOfPure h hx ((hu _).mp au).2
    exact ⟨a,s,y,v,p,e _ _ _ _ v p,(corrDom h fam hx Dg p).mpr dy⟩
  intro wf
  apply wf
  refine ⟨f,gf,?_⟩
  intro i hi
  obtain ⟨j,hj,ij⟩ := (D01_09e1.omega h).1.2 i hi
  obtain ⟨a,s,y,v,p,⟨q,vq,eq⟩,hy⟩ := read i hi
  obtain ⟨b,u,z,w,r,⟨l,vl,el⟩,hz⟩ := read j hj
  obtain ⟨k,m,n,ku,am,bn,lt⟩ := step i j a b y z ij v w
  obtain ⟨c,d'⟩ := corrOfPure h hx ((hu _).mp ku).2
  have sc := corrSub h hx p d' am.1.2.2.1
  have uc := corrSub h hx r d' bn.1.2.2.1
  rw [(corrMap h fam hx Dg p d' sc hy).mp am,(corrMap h fam hx Dg r d' uc hz).mp bn] at lt
  have pref {s a} (v : Corresponds W P x s a) : ∃ n, W.r n P.ω ∧ cut W.r x n s := by
    obtain ⟨n,hn,rs,_⟩ := v
    exact ⟨n,hn,rs⟩
  exact ⟨j,l,q,ij,vl,vq,u,s,c,z,y,el,eq,hz,hy,pref r,pref p,pref d',uc,sc,lt⟩

-- Convert prefix tags back to even indices, testing each comparison at the endpoint of the common extension.
private theorem evenLimit (good : ¬ Bad W.r P.ω t U) : limitWF W.r P.ω x N J := by
  rintro ⟨d,g,step⟩
  have read (i) (hi : W.r i P.ω) :
      ∃ s a y, Tag W.r d i s y ∧ Corresponds W P x s a ∧ y ∈ N s := by
    obtain ⟨_,_,q,_,_,v,_,s,_,_,y,_,eq,_,hy,_,⟨n,hn,r⟩,_⟩ := step i hi
    obtain ⟨a,p⟩ := corrOfCut h fam hx hn r
    exact ⟨s,a,y,⟨q,v,eq⟩,p,hy⟩
  obtain ⟨f,gf,e⟩ := recode (zf h) g (Corresponds W P x) (corrD P x)
    (fun p q => corrRight h p q) (by
      intro i hi
      obtain ⟨s,a,y,v,p,_⟩ := read i hi
      exact ⟨s,a,y,v,p⟩)
  have mem {s a} (p : Corresponds W P x s a) : W.r a U :=
    (hu a).mpr ⟨pureNat h (corrPure p),corrPure p⟩
  apply good
  refine ⟨f,gf,?_,?_⟩
  · intro i hi
    obtain ⟨s,a,y,v,p,hy⟩ := read i hi
    exact ⟨a,y,e _ _ _ _ v p,mem p,(corrDom h fam hx Dg p).mp hy⟩
  intro i j a b y z ij v w
  have hi := (gf.1.1 i).mpr (by obtain ⟨r,u,_⟩ := v; exact ⟨r,u⟩)
  obtain ⟨k,l,q,ik,vl,vq,u,s,c,z',y',el,eq,hz,hy,⟨m,hm,ru⟩,⟨n,hn,rs⟩,
    ⟨o,ho,rc⟩,uc,sc,lt⟩ := step i hi
  obtain rfl := succEq (zf h) ij ik
  obtain ⟨a',p⟩ := corrOfCut h fam hx hn rs
  obtain ⟨b',r⟩ := corrOfCut h fam hx hm ru
  obtain ⟨d',l'⟩ := corrOfCut h fam hx ho rc
  obtain ⟨rfl,rfl⟩ := tagEq (zf h) gf v (e _ _ _ _ ⟨q,vq,eq⟩ p)
  obtain ⟨rfl,rfl⟩ := tagEq (zf h) gf w (e _ _ _ _ ⟨l,vl,el⟩ r)
  exact ⟨d',J s c y,J u c z,mem l',(corrMap h fam hx Dg p l' sc hy).mpr rfl,
    (corrMap h fam hx Dg r l' uc hz).mpr rfl,lt⟩
end

theorem join_conditional : Expected.join.{u} := by
  intro M _ W P A H T L L₁ R Γ h _ ls _ _ F N J fam x hx
  obtain ⟨t,g,sub⟩ := glue h fam hx
  have dg : Diagram W P F x t := ⟨nice h fam hx g sub,sub,
    fun _ _ _ _ r => stableRow h fam g sub r⟩
  obtain ⟨B,e⟩ := evenSet h
  have co := evenCofinal h fam hx dg e
  refine ⟨t,B,dg.tree,?_,?_,e,co,?_,?_⟩
  · intro n s c a q G r w
    have p : Row W F x n s c a := ⟨r,q,G,w⟩
    exact ⟨sub _ _ _ _ p,dg.stable _ _ _ _ p⟩
  · intro i hi
    obtain ⟨n,s,c,a,⟨r,q,G,w⟩,lt⟩ := cover h fam hx hi
    exact ⟨n,s,c,a,q,G,r,w,lt⟩
  · intro C hc
    exact (splitLines h fam hx dg ls e hc).imp_right (oddBranch h fam hx dg ls hc)
  · obtain ⟨U,hu⟩ := pureSet h
    have incl : setIncl W.r U B := fun a ha => (e a).mpr (.inr ((hu _).mp ha).2)
    have ub : InternalBranchCodes.Unbounded W.r P.ω U := by
      intro i hi
      obtain ⟨_,_,_,a,r,lt⟩ := cover h fam hx hi
      have v := rowInfo fam r
      exact ⟨a,(hu a).mpr ⟨v.2.2.1.1,_,v.1,v.2.1⟩,lt⟩
    have eq := (InternalBranchCodes.branch W.r (zfc h) P.ω (D01_09e1.omega h) t dg.tree B co).2.2 U incl ub
    rw [← eq]
    exact ⟨evenLimit h fam hx dg hu,fun wf bad => prefixDescent h fam hx dg hu bad wf⟩

end PC2D1.FND06.InternalJoin

universe v8_closure_bbb245830ecb0bda_u0
theorem _root_.«PC2D1».«FND06».«InternalJoin».«join» : _root_.«PC2D1».«FND06».«InternalJoin».«Expected».«join».{v8_closure_bbb245830ecb0bda_u0} :=
  @_root_.«PC2D1».«FND06».«InternalJoin».«join_conditional».{v8_closure_bbb245830ecb0bda_u0}
