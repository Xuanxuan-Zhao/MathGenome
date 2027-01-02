import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TypeArchive
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WoodinSize

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
open PC2D1.FND06.D01_09c2
universe u v
namespace PC2D1.FND06.TypeArchive
variable {M : Type u} {W : World M} {p δ θ γ G H β n e b : M}

theorem Table.total (T : Table W p δ) {a b} (ha : W.r a δ) (hb : W.r b δ) :
    ∃ z, Index W p a b z ∧ W.r z δ := by
  obtain ⟨C,h⟩ := T
  exact ⟨_,(h a b _).mpr ⟨ha,hb,rfl⟩,(C.pair ⟨a,ha⟩ ⟨b,hb⟩).property⟩

theorem Table.unique (T : Table W p δ) {a b z w}
    (h : Index W p a b z) (k : Index W p a b w) : z = w := by
  obtain ⟨C,r⟩ := T
  obtain ⟨ha,hb,rfl⟩ := (r _ _ _).mp h
  obtain ⟨_,_,rfl⟩ := (r _ _ _).mp k
  rfl

theorem Table.inj (T : Table W p δ) {a b c d z}
    (h : Index W p a b z) (k : Index W p c d z) : a = c ∧ b = d := by
  obtain ⟨C,r⟩ := T
  obtain ⟨ha,hb,rfl⟩ := (r _ _ _).mp h
  obtain ⟨hc,hd,e⟩ := (r _ _ _).mp k
  have l := C.inj ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ (Subtype.ext e.symm)
  exact ⟨congrArg Subtype.val l.1,congrArg Subtype.val l.2⟩

theorem Table.triple (T : Table W p δ) {a b c} (ha : W.r a δ) (hb : W.r b δ)
    (hc : W.r c δ) : ∃ z, Triple W p a b c z := by
  obtain ⟨w,hw,wd⟩ := T.total hb hc
  obtain ⟨z,hz,_⟩ := T.total ha wd
  exact ⟨z,w,hw,hz⟩

theorem Table.tripleInj (T : Table W p δ) {a b c d i k z}
    (h : Triple W p a b c z) (h' : Triple W p d i k z) : a = d ∧ b = i ∧ c = k := by
  obtain ⟨w,l,r⟩ := h
  obtain ⟨v,s,t⟩ := h'
  obtain ⟨rfl,rfl⟩ := T.inj r t
  exact ⟨rfl,T.inj l s⟩

theorem readEntry (T : Table W p δ) (h : ∀ z, W.r z H ↔ Slice W p G β δ z)
    {d} (hg : graphOn W.r G d) (bg : W.r β γ) (gd : W.r γ δ) (ig : Inacc W γ)
    (row : graphValue W.r G γ (W.pair n (W.pair e b))) {i k}
    (hi : W.r i δ) (hk : W.r k δ) : Bit W p H γ i k ↔ Entry W γ n e b i k := by
  constructor
  · rintro ⟨z,t,hz⟩
    obtain ⟨a,f,c,m,j,l,_,_,_,v,u,s⟩ := (h z).mp hz
    obtain ⟨rfl,rfl,rfl⟩ := T.tripleInj t s
    have eq := (hg.1.2 γ ((hg.1.1 γ).mpr ⟨_,row⟩)).unique row v
    obtain ⟨rfl,eq'⟩ := W.pair_injective eq
    obtain ⟨rfl,rfl⟩ := W.pair_injective eq'
    exact u
  · intro u
    obtain ⟨z,t⟩ := T.triple gd hi hk
    exact ⟨z,t,(h z).mpr ⟨γ,e,b,n,i,k,bg,gd,ig,row,u,t⟩⟩

theorem decodeRow [Nonempty M] (Z : SetTheory.models W.r Core.ZFC)
    (T : Table W p δ) (h : ∀ z, W.r z H ↔ Slice W p G β δ z)
    {d} (hg : graphOn W.r G d) (bg : W.r β γ) (gd : W.r γ δ) (ig : Inacc W γ)
    (row : graphValue W.r G γ (W.pair n (W.pair e b))) (en : EnumV W γ e)
    {A η x} (real : Internal.Realizes W A η δ n x γ b) (ng : W.r n γ) :
    Decode W p H γ n e b := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨C,ct⟩ := T
  have sub := ((ordinalRealize W.r (fun _ => δ) ()).2.1.mp C.ord).1 γ gd
  have read := @readEntry M W p δ γ G H β n e b ⟨C,ct⟩ h d hg bg gd ig row
  have ne {i} (hi : W.r i γ) : i ≠ γ := fun eq => irreflSet F γ (eq ▸ hi)
  have ir := irreflSet F γ
  have edge {i k} (hi : W.r i γ) (hk : W.r k γ) :
      Bit W p H γ i k ↔ Edge W e i k := by
    rw [read (sub i hi) (sub k hk)]
    simp [Entry,ne hi,ne hk,hi,hk]
  have form {i} (hi : W.r i γ) :
      Bit W p H γ i γ ↔ ∃ y, graphValue W.r e i y ∧ W.r y b := by
    rw [read (sub i hi) gd]
    simp [Entry,ne hi,hi,ir]
  refine ⟨ng,(read gd gd).mpr (.inl ⟨rfl,rfl⟩),?_,en.1,?_,?_⟩
  · intro k hk
    rw [read gd (sub k hk)]
    simp [Entry,ir,ne hk]
  · intro i y ev z
    have hi := (en.1.1.1 i).mpr ⟨y,ev⟩
    constructor
    · intro zy
      obtain ⟨K,L⟩ := closedLevel F real.1
      have yz := (L.level y).mp ((en.2.1 y).mpr ⟨i,ev⟩)
      obtain ⟨k,v⟩ := (en.2.1 z).mp ((L.level z).mpr (L.trans y yz z zy))
      have hk := (en.1.1.1 k).mpr ⟨z,v⟩
      exact ⟨k,hk,(edge hk hi).mpr ⟨z,y,v,ev,zy⟩,v⟩
    · rintro ⟨k,hk,bit,v⟩
      obtain ⟨a,c,va,vc,ac⟩ := (edge hk hi).mp bit
      exact (en.1.1.2 k hk).unique va v ▸ (en.1.1.2 i hi).unique vc ev ▸ ac
  · intro y
    constructor
    · intro hy
      have recd : Internal.Record W n γ b := by
        refine ⟨real.2.2.2.1.1,real.1,?_⟩
        intro c hc
        have hc' : c ∈ Internal.completeType W A η n γ δ x := real.2.2.2.2 ▸
          (show c ∈ {t | W.r t b} from hc)
        exact hc'.1
      obtain ⟨i,v⟩ := (en.2.1 y).mp ((ranks W Z n γ b recd).1 y hy)
      have hi := (en.1.1.1 i).mpr ⟨y,v⟩
      exact ⟨i,hi,(form hi).mpr ⟨y,v,hy⟩,v⟩
    · rintro ⟨i,hi,bit,v⟩
      obtain ⟨a,va,ha⟩ := (form hi).mp bit
      exact (en.1.1.2 i hi).unique va v ▸ ha

open JointFoundations.FND02.Reflection

theorem collapseUnique [Nonempty M] (F : modelsZF W.r) {f : M} {R : M → M → Prop}
    (he : graphOn W.r e γ) (hf : graphOn W.r f γ)
    (ce : Collapse.equation W.r (fun i => W.r i γ) R (graphValue W.r e))
    (cf : Collapse.equation W.r (fun i => W.r i γ) R (graphValue W.r f)) : e = f := by
  have agree : ∀ x i y, graphValue W.r e i x → graphValue W.r f i y → x = y := by
    refine setInduction F ?_ ?_
    · repeat' first | refine dgraph (W := W) _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
    intro x ih i y hx hy
    apply setExt F
    intro z
    rw [ce i x hx,cf i y hy]
    constructor
    · rintro ⟨k,hk,r,v⟩
      obtain ⟨t,ht⟩ := (hf.1.2 k hk).exists
      have eq := ih z ((ce i x hx z).mpr ⟨k,hk,r,v⟩) k t v ht
      exact ⟨k,hk,r,eq.symm ▸ ht⟩
    · rintro ⟨k,hk,r,v⟩
      obtain ⟨t,ht⟩ := (he.1.2 k hk).exists
      have eq := ih t ((ce i x hx t).mpr ⟨k,hk,r,ht⟩) k z ht v
      exact ⟨k,hk,r,eq ▸ ht⟩
  apply setExt F
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,x,k⟩ := he.2 z hz
    obtain ⟨y,v⟩ := (hf.1.2 i hi).exists
    obtain rfl := agree x i y ⟨z,hz,k⟩ v
    obtain ⟨w,hw,l⟩ := v
    exact (pairExists W.r F _ _).unique l k ▸ hw
  · intro hz
    obtain ⟨i,hi,y,k⟩ := hf.2 z hz
    obtain ⟨x,v⟩ := (he.1.2 i hi).exists
    obtain rfl := agree x i y v ⟨z,hz,k⟩
    obtain ⟨w,hw,l⟩ := v
    exact (pairExists W.r F _ _).unique l k ▸ hw

theorem dIndex [Nonempty M] (F : modelsZF W.r) (p : M) {α : Type} (a b z : α) :
    D W.r (fun s => Index W p (s a) (s b) (s z)) := by
  have h : D W.r (fun s : α → M => ∃ t, t = W.pair (s a) (s b) ∧ graphValue W.r p t (s z)) :=
    D.ex ((dpair F (some a) (some b) none).and (dgraph (W := W) p none (some z)))
  exact h.cong fun _ => by simp [Index]

theorem Table.dominate [Nonempty M] (T : Table W p δ) (F : modelsZF W.r) :
    ∀ z a b, Index W p a b z → (W.r a z ∨ a = z) ∧ (W.r b z ∨ b = z) := by
  obtain ⟨C,ct⟩ := T
  have o := (ordinalRealize W.r (fun _ => δ) ()).2.1.mp C.ord
  refine setInduction F ?_ ?_
  · repeat' first | refine dIndex F _ _ _ _ | refine deq _ _ _ | refine D.mem _ _ _ | apply dor | apply D.all | apply D.imp | apply D.and
  intro z ih a b h
  obtain ⟨ha,hb,eq⟩ := (ct a b z).mp h
  have hz : W.r z δ := eq ▸ (C.pair ⟨a,ha⟩ ⟨b,hb⟩).property
  obtain ⟨t,ht,top⟩ : ∃ t, W.r t δ ∧ Maximum W.r a b t := by
    rcases o.2.2.2.1 a ha b hb with e|e|e
    · exact ⟨a,ha,.inl ⟨rfl,.inl e.symm⟩⟩
    · exact ⟨b,hb,.inr ⟨rfl,e⟩⟩
    · exact ⟨a,ha,.inl ⟨rfl,.inr e⟩⟩
  have bad (lt : W.r z t) : False := by
    let i : Below W.r δ := ⟨z,hz⟩
    have l : W.r (C.pair i i).val z := by
      rw [← eq]
      exact (C.order i i _ _).mpr ⟨z,t,.inl ⟨rfl,.inl rfl⟩,top,.inl lt⟩
    have hz' := ordMember o hz
    rcases (ih _ l z z ((ct _ _ _).mpr ⟨hz,hz,rfl⟩)).1 with g|g
    · exact irreflSet F z (hz'.1 _ l _ g)
    · exact irreflSet F z (g.symm ▸ l)
  have ok {x} (hx : W.r x δ) (l : W.r x t ∨ x = t) : W.r x z ∨ x = z := by
    rcases o.2.2.2.1 x hx z hz with e|e|e
    · exact .inr e
    · exact .inl e
    · exact (bad (l.elim (fun h => (ordMember o ht).1 x h z e) (fun h => h ▸ e))).elim
  rcases top with ⟨rfl,l⟩|⟨rfl,l⟩
  · exact ⟨ok ha (.inr rfl),ok hb (Or.symm l)⟩
  · exact ⟨ok ha (.inl l),ok hb (.inr rfl)⟩

theorem cardinalOfInacc [Nonempty M] (h : Inacc W θ) :
    isInitial W.r θ ∧ ∃ o, Omega.leastInductive W.r o ∧ setIncl W.r o θ := by
  let _ := Core.interpret W.r
  unfold Inacc Core.stronglyInaccessible Core.uncountableRegular Core.satisfies at h
  simp only [FirstOrder.Language.Formula.realize_inf] at h
  exact (sizeRealize W.r (fun _ => θ) () ()).2.2.2.mp
    (((cofinalRealize W.r (fun _ => θ) () ()).2.2.mp h.1.1).1)

theorem dInacc [Nonempty M] {α : Type} (i : α) :
    D W.r (fun s => Inacc W (s i)) :=
  ⟨Unit,inferInstance,Core.stronglyInaccessible (),fun _ => .inl i,fun _ => Iff.rfl⟩

theorem dRow [Nonempty M] (F : modelsZF W.r) {α : Type} (G : M) (i n e b : α) :
    D W.r (fun s => graphValue W.r G (s i) (W.pair (s n) (W.pair (s e) (s b)))) := by
  have d : D W.r (fun s : α → M => ∃ x, x = W.pair (s e) (s b) ∧
      ∃ y, y = W.pair (s n) x ∧ graphValue W.r G (s i) y) := by
    repeat' first | refine dpair F _ _ _ | refine dgraph (W := W) _ _ _ | apply D.ex | apply D.and
  exact d.cong fun _ => by simp

theorem dEntry [Nonempty M] {α : Type} (a n e b i k : α) :
    D W.r (fun s => Entry W (s a) (s n) (s e) (s b) (s i) (s k)) := by
  unfold Entry Edge
  repeat' first | refine graphD _ _ _ _ | refine deq _ _ _ | refine D.mem _ _ _ | apply dor | apply D.ex | apply D.and

theorem dSlice [Nonempty M] (F : modelsZF W.r) (p G : M) {α : Type} (a t z : α) :
    D W.r (fun s => Slice W p G (s a) (s t) (s z)) := by
  unfold Slice Triple
  repeat' first | refine dEntry (W := W) _ _ _ _ _ _ | refine dInacc (W := W) _ | refine dRow F _ _ _ _ _ | refine dIndex F _ _ _ _ | refine D.mem _ _ _ | apply D.ex | apply D.and

theorem cutSet [Nonempty M] (F : modelsZF W.r) (d : M) {P : M → Prop}
    (h : D W.r (fun s : Unit → M => P (s ()))) :
    ∃ a, ∀ x, W.r x a ↔ W.r x d ∧ P x := by
  obtain ⟨i,q,v,hq⟩ := one (P := P) h
  obtain ⟨a,ha,_⟩ := exactSubset W.r F q v d
  exact ⟨a,fun x => (ha x).trans (and_congr_right' (hq x))⟩

def ClosedAt (W : World M) (p θ : M) :=
  ∀ a b z, Index W p a b z → (W.r z θ ↔ W.r a θ ∧ W.r b θ)

theorem sliceCut {A η x} (rows : Rows W A η δ n x β G)
    (ot : isOrdSet W.r θ) (sub : setIncl W.r θ δ) (cl : ClosedAt W p θ) (z : M) :
    Slice W p G β δ z ∧ W.r z θ ↔ Slice W p G β θ z := by
  constructor
  · rintro ⟨⟨a,f,c,m,i,k,l,_,ia,v,u,w,s,t⟩,hz⟩
    exact ⟨a,f,c,m,i,k,l,((cl _ _ _ t).mp hz).1,ia,v,u,w,s,t⟩
  rintro ⟨a,f,c,m,i,k,l,at',ia,v,u,w,s,t⟩
  have ad := sub _ at'
  refine ⟨⟨a,f,c,m,i,k,l,ad,ia,v,u,w,s,t⟩,(cl _ _ _ t).mpr ⟨at',(cl _ _ _ s).mpr ?_⟩⟩
  obtain ⟨d,hd,hg,hr⟩ := rows
  have ha := (hd a).mpr ⟨l,ad,ia⟩
  obtain ⟨e,b,h,_,_,na⟩ := hr a ha
  obtain ⟨rfl,_⟩ := W.pair_injective ((hg.1.2 a ha).unique v h)
  have inc := ot.1 a at'
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hi,rfl,_⟩|⟨hi,hk,_⟩
  · exact ⟨at',at'⟩
  · exact ⟨at',inc _ na⟩
  · exact ⟨inc _ hi,at'⟩
  · exact ⟨inc _ hi,inc _ hk⟩

theorem archiveFromRows (idx : Expected.indexing.{u})
    (build : ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
      ∀ A, Hierarchy W A → ∀ δ η n x β, Woodin.IsWoodin W.r δ →
      IsOrdinal W.r η → W.r δ η → Internal.Tuple W η n x → W.r β δ →
      ∃ G, Rows W A η δ n x β G) : Expected.archive.{u} := by
  intro M _ W Z A ha δ η n x β wd ho lt ht bd
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨G,rows⟩ := build W Z A ha δ η n x β wd ho lt ht bd
  obtain ⟨id,inf⟩ := cardinalOfInacc (W := W) (WoodinSize.size W.r Z δ wd).1
  obtain ⟨p,T,bound,cl⟩ := idx W Z δ id inf
  obtain ⟨H,h⟩ := cutSet F δ (P := Slice W p G β δ)
    ((dSlice F p G (0 : Fin 3) 1 2).sub ![.inr β,.inr δ,.inl ()])
  have exactH (z) : W.r z H ↔ Slice W p G β δ z := by
    rw [h]
    apply and_iff_right_of_imp
    rintro ⟨a,f,c,m,i,k,l,ad,ia,v,u,w,s,t⟩
    obtain ⟨C,ct⟩ := T
    obtain ⟨r,r',rfl⟩ := (ct _ _ _).mp t
    exact (C.pair ⟨_,r⟩ ⟨_,r'⟩).property
  have rows' := rows
  obtain ⟨d,hd,hg,hr⟩ := rows'
  refine ⟨p,G,H,T,rows,fun z hz => ((h z).mp hz).1,?_,?_,?_⟩
  · obtain ⟨a,l,ad,meas⟩ := (WoodinSize.size W.r Z δ wd).2 β bd
    have ia : Inacc W a := Measure.stronglyInaccessible W.r Z a meas
    obtain ⟨e,b,v,_⟩ := hr a ((hd a).mpr ⟨l,ad,ia⟩)
    obtain ⟨z,t⟩ := T.triple ad ad ad
    exact ⟨z,(exactH z).mpr ⟨a,e,b,n,a,a,l,ad,ia,v,.inl ⟨rfl,rfl⟩,t⟩⟩
  · intro z hz
    obtain ⟨a,f,c,m,i,k,l,_,_,_,_,w,_,t⟩ := (exactH z).mp hz
    rcases (bound _ _ _ t).1 with az|eq
    · exact (ordMember id.1 ((h z).mp hz).1).1 a az β l
    · exact eq ▸ l
  intro θ it sub
  obtain ⟨ic,io⟩ := cardinalOfInacc it
  refine ⟨cutSet F H (P := fun z => W.r z θ)
    ((D.mem W.r true false).sub (fun i => if i then .inl () else .inr θ)),?_,?_⟩
  · intro z
    rw [exactH]
    exact sliceCut rows ic.1 sub (cl θ ic io sub) z
  intro γ bg gt ig
  have gd := sub _ gt
  obtain ⟨e,b,v,en,re,ng⟩ := hr γ ((hd γ).mpr ⟨bg,gd,ig⟩)
  exact ⟨e,b,v,re,en,decodeRow Z T exactH hg bg gd ig v en re ng⟩

section
variable [Nonempty M]

open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
theorem inaccDomain (F : modelsZF W.r) (ig : Inacc W γ) (hn : Internal.NatCode W n) :
    Domain W γ ∧ W.r n γ := by
  obtain ⟨ic,o,lo,sub⟩ := cardinalOfInacc ig
  have lim := infiniteInitialLimit W.r F γ o ic lo sub
  have above (x) (hx : W.r x γ) : ∃ y, W.r x y ∧ W.r y γ := by
    by_contra bad
    apply lim.2
    refine ⟨x,fun y => ⟨?_,fun h => h.elim (ic.1.1 x hx y) (fun e => e.symm ▸ hx)⟩⟩
    intro hy
    rcases ic.1.2.2.2.1 y hy x hx with e|e|e
    · exact .inr e
    · exact .inl e
    · exact (bad ⟨y,e,hy⟩).elim
  have og := (ordinalRealize W.r (fun _ => γ) ()).2.1.mpr ic.1
  have mem : ∃ w, W.r w γ ∧ Omega.leastInductive W.r w := by
    let _ := Core.interpret W.r
    unfold Inacc Core.stronglyInaccessible Core.uncountableRegular Core.satisfies at ig
    simp only [FirstOrder.Language.Formula.realize_inf,Core.bex,existClause,memReal,realOmegaSet,Option.elim] at ig
    exact ig.1.2
  obtain ⟨w,hw,ow⟩ := mem
  obtain ⟨t,ot,nt⟩ := natFacts F hn
  exact ⟨⟨og,⟨w,(UP.omegaReal _).mpr ow,hw⟩,above⟩,sub n (ot.2 o lo.1 n nt)⟩

theorem enumerate (Z : SetTheory.models W.r Core.ZFC) (ig : Inacc W γ) :
    ∃ e, EnumV W γ e := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 γ (cardinalOfInacc ig).1.1).exists
  have ac : Core.satisfies W.r Core.choiceAx default := Z _ (.inl rfl)
  have c := (rankSizes W.r F ac (fun _ => γ) () ig q Fin.elim0 _ V).2 K hK
  obtain ⟨e,he,ran,inj⟩ := cantorBernstein W.r F γ K
    (sizeInjections F c.2.2.1).2 (sizeInjections F c.2.2.1).1
  exact ⟨e,he,fun x => (inVIff F V hK x).trans (ran x),inj⟩

theorem dEnum (Z : SetTheory.models W.r Core.ZFC) {α : Type} (a e : α) :
    D W.r (fun s => EnumV W (s a) (s e)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold EnumV
  apply D.and
  · obtain ⟨f,h⟩ := Uniform.graph.{u} true false
    exact ⟨Bool,inferInstance,f,fun i => .inl (if i then e else a),fun s => h W Z _⟩
  repeat' first | refine dInV F _ _ | refine graphD _ _ _ _ | refine deq _ _ _ | apply diff | apply D.ex | apply D.all | apply D.imp | apply D.and

def Payload (W : World M) (A : M → Stage M) (η δ n x γ y : M) :=
  ∃ e b, y = W.pair n (W.pair e b) ∧ EnumV W γ e ∧
    ∀ c, W.r c b ↔ Internal.legal W n γ c ∧ Internal.truth W (A η) η n γ δ x c

theorem dPayload (Z : SetTheory.models W.r Core.ZFC) (A : M → Stage M) (η δ n x : M) :
    D W.r (fun s : Bool → M => Payload W A η δ n x (s true) (s false)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have d : D W.r (fun s : Fin 6 → M => ∃ e b, (∃ t, t = W.pair e b ∧ s 5 = W.pair (s 2) t) ∧
      EnumV W (s 4) e ∧ ∀ c, W.r c b ↔ Internal.legal W (s 2) (s 4) c ∧
        Internal.truth W (A η) (s 0) (s 2) (s 4) (s 1) (s 3) c) := by
    repeat' first | refine dpair F _ _ _ | refine dEnum Z _ _ | refine dLegal F _ _ _ | refine dTruth F _ _ _ _ _ _ _ | refine D.mem _ _ _ | apply diff | apply D.ex | apply D.all | apply D.and
  exact (d.sub ![.inr η,.inr δ,.inr n,.inr x,.inl true,.inl false]).cong fun s => by
    simp [Payload]

end

theorem archiveOfIndexing (idx : Expected.indexing.{u}) : Expected.archive.{u} := by
  apply archiveFromRows idx
  intro M _ W Z A _ δ η n x β _ ho lt ht _
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ac : Core.satisfies W.r Core.choiceAx default := Z _ (.inl rfl)
  have d : D W.r (fun s : Unit → M => W.r β (s ()) ∧ Inacc W (s ())) :=
    ((D.mem W.r true false).sub (fun i => if i then .inr β else .inl ())).and (dInacc ())
  obtain ⟨a,ha⟩ := cutSet F δ (P := fun i => W.r β i ∧ Inacc W i) d
  have oa := (ordinalRealize W.r (fun _ => η) ()).2.1.mp ho
  have iv := ordinalInV F ho lt
  obtain ⟨k,q,v,spec⟩ := D.binary (R := Payload W A η δ n x) (dPayload Z A η δ n x)
  have total (i) (hi : W.r i a) : ∃ y, instanceRel W.r q v i y := by
    obtain ⟨id,_,ig⟩ := (ha i).mp hi
    obtain ⟨e,en⟩ := enumerate Z ig
    obtain ⟨dom,_⟩ := inaccDomain F ig ht.1
    obtain ⟨b,re⟩ := types W Z A η δ n x i ho dom (oa.1 δ lt i id) iv ht
    refine ⟨_,(spec _ _).mpr ⟨e,b,rfl,en,?_⟩⟩
    intro c
    exact Set.ext_iff.mp re.2.2.2.2 c
  obtain ⟨G,hg,h⟩ := Los.chooseGraph F ac q v total
  refine ⟨G,a,fun i => (ha i).trans (by tauto),hg,?_⟩
  intro i hi
  obtain ⟨id,_,ig⟩ := (ha i).mp hi
  obtain ⟨dom,ng⟩ := inaccDomain F ig ht.1
  obtain ⟨y,hy⟩ := (hg.1.2 i hi).exists
  obtain ⟨e,b,rfl,en,body⟩ := (spec _ _).mp (h i hi y hy)
  exact ⟨e,b,hy,en,⟨dom,oa.1 δ lt i id,iv,ht,Set.ext body⟩,ng⟩

section Order
variable [Nonempty M] (F : modelsZF W.r)
def Key (W : World M) (x t a b : M) :=
  x = W.pair a b ∧ Maximum W.r a b t

def Earlier (W : World M) (x y : M) :=
  ∃ a b c d, x = W.pair a b ∧ y = W.pair c d ∧ PairBefore W.r a b c d

include F
theorem dKey {α : Type} (x t a b : α) :
    D W.r (fun s => Key W (s x) (s t) (s a) (s b)) := by
  unfold Key Maximum
  repeat' first | refine dpair F _ _ _ | refine deq _ _ _ | refine D.mem _ _ _ | apply dor | apply D.and

theorem dEarlier {α : Type} (x y : α) :
    D W.r (fun s => Earlier W (s x) (s y)) := by
  unfold Earlier PairBefore Maximum
  repeat' first | refine dpair F _ _ _ | refine deq _ _ _ | refine D.mem _ _ _ | apply dor | apply D.ex | apply D.and

theorem makeRel (a : M) (R : M → M → Prop) (d : Def₂ W.r R) :
    ∃ r, (∀ z, W.r z r → ∃ x, W.r x a ∧ ∃ y, W.r y a ∧ kuratowski W.r x y z) ∧
    ∀ x, W.r x a → ∀ y, W.r y a → (graphValue W.r r x y ↔ R x y) := by
  obtain ⟨p,hp,_⟩ := existsProduct W.r F a a
  have defn : D W.r (fun s : Unit → M => ∃ x y, s () = W.pair x y ∧ R x y) :=
    D.ex (D.ex ((dpair F (some none) none (some (some ()))).and (d _ _)))
  obtain ⟨r,hr⟩ := cutSet F p (P := fun z => ∃ x y, z = W.pair x y ∧ R x y) defn
  refine ⟨r,fun z hz => (hp z).mp ((hr z).mp hz).1,?_⟩
  intro x hx y hy
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨u,v,rfl,h⟩ := ((hr z).mp hz).2
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords F k (W.pairs _ _)
    exact h
  · intro h
    exact ⟨_,(hr _).mpr ⟨(hp _).mpr ⟨x,hx,y,hy,W.pairs _ _⟩,x,y,rfl,h⟩,W.pairs _ _⟩

omit F [Nonempty M] in
theorem maxOf (o : isOrdSet W.r δ) {a b} (ha : W.r a δ) (hb : W.r b δ) :
    ∃ t, W.r t δ ∧ Maximum W.r a b t := by
  rcases o.2.2.2.1 a ha b hb with e|e|e
  · exact ⟨a,ha,.inl ⟨rfl,.inl e.symm⟩⟩
  · exact ⟨b,hb,.inr ⟨rfl,e⟩⟩
  · exact ⟨a,ha,.inl ⟨rfl,.inr e⟩⟩

omit F [Nonempty M] in
theorem maxBounds {a b t} (h : Maximum W.r a b t) :
    (W.r a t ∨ a = t) ∧ (W.r b t ∨ b = t) := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨.inr rfl,Or.symm h⟩
  · exact ⟨.inl h,.inr rfl⟩

theorem keyUnique (o : isOrdSet W.r δ) {x t a b u c d} (ht : W.r t δ)
    (h : Key W x t a b) (g : Key W x u c d) : t = u ∧ a = c ∧ b = d := by
  obtain ⟨rfl,rfl⟩ := W.pair_injective (h.1.symm.trans g.1)
  refine ⟨?_,rfl,rfl⟩
  have bad {i j} (hi : W.r i δ) (e : W.r j i) (l : W.r i j) : False :=
    irreflSet F _ ((ordMember o hi).1 _ e _ l)
  rcases h.2 with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases g.2 with ⟨rfl,g⟩|⟨rfl,g⟩
  · rfl
  · exact h.elim Eq.symm (fun l => (bad ht l g).elim)
  · exact g.elim id (fun l => (bad ht h l).elim)
  · rfl

theorem productKey (o : isOrdSet W.r δ) {P x} (prod : isProduct W.r δ δ P) (hx : W.r x P) :
    ∃ t a b, W.r t δ ∧ W.r a δ ∧ W.r b δ ∧ Key W x t a b := by
  obtain ⟨a,ha,b,hb,k⟩ := (prod x).mp hx
  obtain ⟨t,ht,m⟩ := maxOf o ha hb
  exact ⟨t,a,b,ht,ha,hb,(pairExists W.r F a b).unique k (W.pairs _ _),m⟩

theorem earlierIff (o : isOrdSet W.r δ) {x t a b y u c d} (ht : W.r t δ) (hu : W.r u δ)
    (h : Key W x t a b) (g : Key W y u c d) :
    Earlier W x y ↔ W.r t u ∨ (t = u ∧ (W.r a c ∨ (a = c ∧ W.r b d))) := by
  constructor
  · rintro ⟨i,j,k,l,e,f,s,v,m,n,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := keyUnique F o ht h ⟨e,m⟩
    obtain ⟨rfl,rfl,rfl⟩ := keyUnique F o hu g ⟨f,n⟩
    exact r
  · exact fun r => ⟨a,b,c,d,h.1,g.1,t,u,h.2,g.2,r⟩

theorem minimum (o : isOrdSet W.r δ) {R : M → Prop}
    (d : D W.r (fun s : Unit → M => R (s ()))) {x} (hx : W.r x δ) (r : R x) :
    ∃ t, W.r t δ ∧ R t ∧ ∀ y, W.r y δ → R y → ¬ W.r y t := by
  obtain ⟨a,ha⟩ := cutSet F δ (P := R) d
  obtain ⟨t,ht,l⟩ := o.2.1 a (fun y hy => ((ha y).mp hy).1) ⟨x,(ha x).mpr ⟨hx,r⟩⟩
  exact ⟨t,((ha t).mp ht).1,((ha t).mp ht).2,fun y hy h => l y ((ha y).mpr ⟨hy,h⟩)⟩

theorem orderedPairs (o : isOrdSet W.r δ) {P} (prod : isProduct W.r δ δ P) :
    ∃ r, wellOrdersSet W.r P r ∧
      ∀ x, W.r x P → ∀ y, W.r y P → (graphValue W.r r x y ↔ Earlier W x y) := by
  obtain ⟨r,h,rel⟩ := makeRel F P (Earlier W) (fun x y => dEarlier F x y)
  refine ⟨r,⟨h,?_,?_,?_,?_⟩,rel⟩
  · rintro B sub ⟨x,hx⟩
    obtain ⟨t,a,b,ht,ha,hb,k⟩ := productKey F o prod (sub _ hx)
    let R := fun i => ∃ y c d, W.r y B ∧ Key W y i c d
    have dR : D W.r (fun s : Unit → M => R (s ())) := by
      unfold R
      repeat' first | refine dparam (W := W) _ _ | refine dKey F _ _ _ _ | apply D.ex | apply D.and
    obtain ⟨u,hu,⟨y,c,d,hy,l⟩,lu⟩ := minimum F o (R := R) dR ht ⟨x,a,b,hx,k⟩
    obtain ⟨v,g,j,hv,hg,hj,k'⟩ := productKey F o prod (sub _ hy)
    obtain ⟨rfl,rfl,rfl⟩ := keyUnique F o hu l k'
    let S := fun i => ∃ z w, W.r z B ∧ Key W z u i w
    have dS : D W.r (fun s : Unit → M => S (s ())) := by
      unfold S
      apply D.ex
      apply D.ex
      apply D.and
      · exact dparam (W := W) _ _
      exact (dKey F (0 : Fin 4) 1 2 3).sub ![.inl (some none),.inr u,.inl (some (some ())),.inl none]
    obtain ⟨i,hi,⟨z,w,hz,m⟩,li⟩ := minimum F o (R := S) dS hg ⟨y,d,hy,l⟩
    obtain ⟨v,g,j,hv,hg,hj,k'⟩ := productKey F o prod (sub _ hz)
    obtain ⟨rfl,rfl,rfl⟩ := keyUnique F o hu m k'
    let T := fun j => ∃ z, W.r z B ∧ Key W z u i j
    have dT : D W.r (fun s : Unit → M => T (s ())) := by
      unfold T
      apply D.ex
      apply D.and
      · exact dparam (W := W) _ _
      exact (dKey F (0 : Fin 4) 1 2 3).sub ![.inl none,.inr u,.inr i,.inl (some ())]
    obtain ⟨j,hj,⟨z',hz',n⟩,lj⟩ := minimum F o (R := T) dT hj ⟨z,hz,m⟩
    refine ⟨z',hz',?_⟩
    intro q hq lt
    obtain ⟨s,f,g,hs,hf,hgg,kq⟩ := productKey F o prod (sub _ hq)
    rcases (earlierIff F o hs hu kq n).mp ((rel _ (sub _ hq) _ (sub _ hz')).mp lt) with e|⟨rfl,e|⟨rfl,e⟩⟩
    · exact lu s hs ⟨q,f,g,hq,kq⟩ e
    · exact li f hf ⟨q,g,hq,kq⟩ e
    · exact lj g hgg ⟨q,hq,kq⟩ e
  · intro x hx lt
    obtain ⟨t,a,b,ht,_,_,k⟩ := productKey F o prod hx
    rcases (earlierIff F o ht ht k k).mp ((rel _ hx _ hx).mp lt) with l|⟨_,l|⟨_,l⟩⟩ <;> exact irreflSet F _ l
  · intro x hx y hy
    obtain ⟨t,a,b,ht,ha,hb,k⟩ := productKey F o prod hx
    obtain ⟨u,c,d,hu,hc,hd,l⟩ := productKey F o prod hy
    rw [rel _ hx _ hy,rel _ hy _ hx,earlierIff F o ht hu k l,earlierIff F o hu ht l k]
    have cmp := o.2.2.2.1
    rcases cmp _ ht _ hu with rfl|e|e
    · rcases cmp _ ha _ hc with rfl|e|e
      · rcases cmp _ hb _ hd with rfl|e|e
        · exact .inl (k.1.trans l.1.symm)
        · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩))
        · exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩))
      · exact .inr (.inl (.inr ⟨rfl,.inl e⟩))
      · exact .inr (.inr (.inr ⟨rfl,.inl e⟩))
    · exact .inr (.inl (.inl e))
    · exact .inr (.inr (.inl e))
  · intro x hx y hy z hz
    obtain ⟨t,a,b,ht,ha,hb,k⟩ := productKey F o prod hx
    obtain ⟨u,c,d,hu,hc,hd,l⟩ := productKey F o prod hy
    obtain ⟨v,i,j,hv,hi,hj,m⟩ := productKey F o prod hz
    rw [rel _ hx _ hy,rel _ hy _ hz,rel _ hx _ hz,earlierIff F o ht hu k l,
      earlierIff F o hu hv l m,earlierIff F o ht hv k m]
    rintro (h|⟨rfl,h⟩) (g|⟨rfl,g⟩)
    · exact .inl ((ordMember o hv).1 _ g _ h)
    · exact .inl h
    · exact .inl g
    · refine .inr ⟨rfl,?_⟩
      rcases h with h|⟨rfl,h⟩ <;> rcases g with g|⟨rfl,g⟩
      · exact .inl ((ordMember o hi).1 _ g _ h)
      · exact .inl h
      · exact .inl g
      · exact .inr ⟨rfl,(ordMember o hj).1 _ g _ h⟩

open Arithmetic
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private Arithmetic.upper from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

theorem smallSquare (ac : Core.satisfies W.r Core.choiceAx default)
    (ic : isInitial W.r θ) {o} (lo : Omega.leastInductive W.r o) (sub : setIncl W.r o θ)
    {a P} (ha : W.r a θ) (prod : isProduct W.r a a P) : ¬ injectsInto W.r θ P := by
  intro inj
  obtain ⟨m,⟨cm,im⟩,_⟩ := cardinalExists W.r F ac a
  obtain ⟨Q,q,_⟩ := existsProduct W.r F m m
  have iq := injectionTrans F inj (squareMap F prod q (sizeInjections F cm.2.1).1)
  have bad (i : injectsInto W.r θ m) : False :=
    ic.2 a ha (cantorBernstein W.r F θ a (injectionTrans F i (sizeInjections F cm.2.1).2)
      (inclusionInjection F (ic.1.1 _ ha)))
  have mt : W.r m θ := by
    rcases (ordinalComparison W.r F m θ im.1 ic.1).1 with h|h|h
    · exact h
    · exact (bad (inclusionInjection F (fun x hx => h.symm ▸ hx))).elim
    · exact (bad (inclusionInjection F (im.1.1 _ h))).elim
  have om : setIncl W.r o m := by
    intro i hi
    have no := fun h => finiteSquare F lo h q (injectionTrans F (inclusionInjection F sub) iq)
    rcases ic.1.2.2.2.1 _ (sub i hi) _ mt with h|h|h
    · exact (no (h ▸ hi)).elim
    · exact h
    · exact (no ((omegaOrder W.r F o lo).1 i hi m h)).elim
  obtain ⟨R,r,c⟩ := infiniteSquare W.r F ac m o im lo om
  obtain rfl := (existsProduct W.r F m m).unique r q
  exact bad (injectionTrans F iq (sizeInjections F c.2.1).1)

structure Listing (W : World M) (δ P p d : M) : Prop where
  ord : isOrdSet W.r δ
  prod : isProduct W.r δ δ P
  target : isOrdSet W.r d
  graph : graphOn W.r p P
  ran : isRange W.r p d
  inj : ∀ x y z, graphValue W.r p x z → graphValue W.r p y z → x = y
  order : ∀ x y z w, graphValue W.r p x z → graphValue W.r p y w → (Earlier W x y ↔ W.r z w)

theorem listing (o : isOrdSet W.r δ) : ∃ P p d, Listing W δ P p d := by
  obtain ⟨P,prod,_⟩ := existsProduct W.r F δ δ
  obtain ⟨r,⟨_,wf,irr,tot,tr⟩,rel⟩ := orderedPairs F o prod
  obtain ⟨d,p,od,⟨hp,_,dom,_,ran,j,iso⟩,_⟩ := ordinalOrderType W.r F P r wf irr tot tr
  exact ⟨P,p,d,o,prod,od,hp,ran,j,fun x y z w h g =>
    (rel _ (dom x z h) _ (dom y w g)).symm.trans (iso x y z w h g)⟩

variable {P d : M}
theorem Listing.bound (L : Listing W δ P p d) (ac : Core.satisfies W.r Core.choiceAx default)
    (ic : isInitial W.r θ) {o} (lo : Omega.leastInductive W.r o) (sub : setIncl W.r o θ)
    (inc : setIncl W.r θ δ) {a b z} (ha : W.r a θ) (hb : W.r b θ) (hz : Index W p a b z) :
    W.r z θ := by
  have zd := (L.ran z).mpr ⟨_,hz⟩
  have oz := ordMember L.target zd
  by_contra bad
  have tz : setIncl W.r θ z := by
    rcases (ordinalComparison W.r F θ z ic.1 oz).1 with h|h|h
    · exact oz.1 _ h
    · exact fun _ h' => h ▸ h'
    · exact (bad h).elim
  obtain ⟨u,hu,m⟩ := maxOf ic.1 ha hb
  obtain ⟨v,hv,uv⟩ := Arithmetic.upper F ic lo sub hu
  obtain ⟨Q,hQ,_⟩ := existsProduct W.r F v v
  apply smallSquare F ac ic lo sub hv hQ
  obtain ⟨k,f,s,hs⟩ := D.binary (R := fun i y => graphValue W.r p y i) (dgraph (W := W) p false true)
  refine (buildInjection F θ Q _ f s hs ?_ ?_ ?_).1
  · intro i hi
    obtain ⟨y,hy⟩ := (L.ran i).mp (L.target.1 z zd i (tz i hi))
    exact ⟨y,hy,fun w hw => L.inj w y i hw hy⟩
  · intro i y hi hy
    obtain ⟨t,c,e,ht,_,_,key⟩ := productKey F L.ord L.prod ((L.graph.1.1 y).mpr ⟨i,hy⟩)
    have lt := (L.order _ _ _ _ hy hz).mpr (tz i hi)
    have tv : W.r t v := by
      rcases (earlierIff F L.ord ht (inc _ hu) key (show Key W (W.pair a b) u a b from ⟨rfl,m⟩)).mp lt with l|⟨rfl,_⟩
      · exact (ordMember ic.1 hv).1 u uv t l
      · exact uv
    have incl := (ordMember ic.1 hv).1 t tv
    obtain ⟨lc,le⟩ := maxBounds key.2
    exact (hQ y).mpr ⟨c,lc.elim (incl _) (fun h => h.symm ▸ tv),e,
      le.elim (incl _) (fun h => h.symm ▸ tv),key.1.symm ▸ W.pairs _ _⟩
  · intro i j y _ _ h g
    exact (L.graph.1.2 _ ((L.graph.1.1 y).mpr ⟨i,h⟩)).unique h g

theorem Listing.table (L : Listing W δ P p d) (ac : Core.satisfies W.r Core.choiceAx default)
    (ic : isInitial W.r δ) {o} (lo : Omega.leastInductive W.r o) (sub : setIncl W.r o δ) :
    Table W p δ := by
  have sd : setIncl W.r d δ := by
    intro z hz
    obtain ⟨y,h⟩ := (L.ran z).mp hz
    obtain ⟨t,a,b,_,ha,hb,k⟩ := productKey F L.ord L.prod ((L.graph.1.1 y).mpr ⟨z,h⟩)
    rw [k.1] at h
    exact L.bound F ac ic lo sub (fun _ l => l) ha hb h
  obtain ⟨Q,hQ,c⟩ := infiniteSquare W.r F ac δ o ic lo sub
  obtain rfl := (existsProduct W.r F δ δ).unique hQ L.prod
  have eq : d = δ := by
    rcases (ordinalComparison W.r F d δ L.target ic.1).2.2.2.1.mp sd with h|h
    · exact (c.2.2 d h ⟨p,L.graph,L.ran,L.inj⟩).elim
    · exact h
  subst d
  have ex (x y : Below W.r δ) : ∃! z, Index W p x.val y.val z :=
    L.graph.1.2 _ ((L.prod _).mpr ⟨_,x.property,_,y.property,W.pairs _ _⟩)
  let pair := fun x y : Below W.r δ => (⟨(ex x y).exists.choose,
    (L.ran _).mpr ⟨_,(ex x y).exists.choose_spec⟩⟩ : Below W.r δ)
  have read (x y : Below W.r δ) : Index W p x.val y.val (pair x y).val :=
    (ex x y).exists.choose_spec
  have get {z} (h : W.r z δ) : ∃ x y, (pair x y).val = z := by
    obtain ⟨w,hw⟩ := (L.ran z).mp h
    obtain ⟨t,a,b,_,ha,hb,k⟩ := productKey F L.ord L.prod ((L.graph.1.1 w).mpr ⟨z,hw⟩)
    rw [k.1] at hw
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,(ex _ _).unique (read _ _) hw⟩
  refine ⟨⟨(ordinalRealize W.r (fun _ => δ) ()).2.1.mpr ic.1,pair,?_,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨x,y,h⟩ := get z.property
    exact ⟨x,y,Subtype.ext h⟩
  · intro x y a b e
    have v : (pair a b).val = (pair x y).val := congrArg Subtype.val e.symm
    obtain ⟨h,k⟩ := W.pair_injective (L.inj _ _ _ (read x y) (v ▸ read a b))
    exact ⟨Subtype.ext h,Subtype.ext k⟩
  · intro x y a b
    rw [← L.order _ _ _ _ (read x y) (read a b)]
    constructor
    · rintro ⟨i,j,k,l,h,g,r⟩
      obtain ⟨rfl,rfl⟩ := W.pair_injective h
      obtain ⟨rfl,rfl⟩ := W.pair_injective g
      exact r
    · exact fun r => ⟨_,_,_,_,rfl,rfl,r⟩
  · intro a b z
    constructor
    · intro hz
      obtain ⟨i,hi,j,hj,k⟩ := (L.prod _).mp ((L.graph.1.1 _).mpr ⟨_,hz⟩)
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords F (W.pairs a b) k
      exact ⟨hi,hj,(ex _ _).unique (read _ _) hz⟩
    · rintro ⟨ha,hb,rfl⟩
      exact read ⟨a,ha⟩ ⟨b,hb⟩
end Order

theorem indexing : Expected.indexing.{u} := by
  rintro M _ W Z δ ic ⟨o,lo,sub⟩
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ac : Core.satisfies W.r Core.choiceAx default := Z _ (.inl rfl)
  obtain ⟨P,p,d,L⟩ := listing F ic.1
  have T := L.table F ac ic lo sub
  refine ⟨p,T,fun a b z => T.dominate F z a b,?_⟩
  rintro θ it ⟨w,lw,sw⟩ inc a b z h
  constructor
  · intro hz
    obtain ⟨l,r⟩ := T.dominate F z a b h
    exact ⟨l.elim (it.1.1 z hz _) (fun e => e.symm ▸ hz),r.elim (it.1.1 z hz _) (fun e => e.symm ▸ hz)⟩
  · exact fun l => L.bound F ac it lw sw inc l.1 l.2 h

theorem archive : Expected.archive.{u} := archiveOfIndexing indexing

structure LocalIndex (W : World M) (p θ : M) : Prop where
  total : ∀ a b, W.r a θ → W.r b θ → ∃ z, Index W p a b z
  pred : ∀ a b z, W.r a θ → W.r b θ → Index W p a b z →
    ∀ w, W.r w z ↔ ∃ i k, W.r i θ ∧ W.r k θ ∧ PairBefore W.r i k a b ∧ Index W p i k w

theorem Table.localIndex (T : Table W p δ) (ot : isOrdSet W.r θ) (inc : setIncl W.r θ δ) :
    LocalIndex W p θ := by
  constructor
  · intro a b ha hb
    obtain ⟨z,h,_⟩ := T.total (inc _ ha) (inc _ hb)
    exact ⟨z,h⟩
  obtain ⟨C,h⟩ := T
  intro a b z ha hb hz w
  obtain ⟨da,db,rfl⟩ := (h _ _ _).mp hz
  constructor
  · intro l
    let : Nonempty M := ⟨δ⟩
    have od := (ordinalRealize W.r (fun _ => δ) ()).2.1.mp C.ord
    have wd := od.1 _ (C.pair ⟨a,da⟩ ⟨b,db⟩).property _ l
    obtain ⟨i,k,e⟩ := C.onto ⟨w,wd⟩
    have eq : (C.pair i k).val = w := congrArg Subtype.val e
    rw [← eq] at l
    have r := (C.order i k ⟨a,da⟩ ⟨b,db⟩).mp l
    refine ⟨i.val,k.val,?_,?_,r,(h _ _ _).mpr ⟨i.property,k.property,eq⟩⟩
    all_goals
      obtain ⟨s,t,m,n,g⟩ := r
      have ht : W.r t θ := n.elim (fun l => l.1.symm ▸ ha) (fun l => l.1.symm ▸ hb)
      have hs := g.elim (ot.1 t ht s) (fun l => l.1.symm ▸ ht)
      obtain ⟨u,v⟩ := maxBounds m
      first | exact u.elim (ot.1 s hs _) (fun l => l.symm ▸ hs) | exact v.elim (ot.1 s hs _) (fun l => l.symm ▸ hs)
  · rintro ⟨i,k,_,_,r,v⟩
    obtain ⟨di,dk,rfl⟩ := (h _ _ _).mp v
    exact (C.order ⟨i,di⟩ ⟨k,dk⟩ _ _).mpr r

theorem LocalIndex.agree [Nonempty M] (F : modelsZF W.r) {q}
    (L : LocalIndex W p θ) (R : LocalIndex W q θ) :
    ∀ z a b y, W.r a θ → W.r b θ → Index W p a b z → Index W q a b y → z = y := by
  refine setInduction F ?_ ?_
  · repeat' first | refine dIndex F _ _ _ _ | refine dparam (W := W) _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro z ih a b y ha hb l r
  apply setExt F
  intro w
  rw [L.pred a b z ha hb l,R.pred a b y ha hb r]
  constructor
  · rintro ⟨i,k,hi,hk,h,g⟩
    obtain ⟨v,t⟩ := R.total i k hi hk
    have eq := ih w ((L.pred _ _ _ ha hb l w).mpr ⟨i,k,hi,hk,h,g⟩) i k v hi hk g t
    exact ⟨i,k,hi,hk,h,eq.symm ▸ t⟩
  · rintro ⟨i,k,hi,hk,h,g⟩
    obtain ⟨v,t⟩ := L.total i k hi hk
    have eq := ih v ((L.pred _ _ _ ha hb l v).mpr ⟨i,k,hi,hk,h,t⟩) i k w hi hk t g
    exact ⟨i,k,hi,hk,h,eq ▸ t⟩

theorem Table.closed [Nonempty M] (Z : SetTheory.models W.r Core.ZFC) (T : Table W p δ)
    (it : Inacc W θ) (inc : setIncl W.r θ δ) : ClosedAt W p θ := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨ic,inf⟩ := cardinalOfInacc it
  obtain ⟨q,Q,_⟩ := indexing W Z θ ic inf
  have eq := LocalIndex.agree F (T.localIndex ic.1 inc) (Q.localIndex ic.1 (fun _ h => h))
  intro a b z h
  constructor
  · intro hz
    obtain ⟨l,r⟩ := T.dominate F z a b h
    exact ⟨l.elim (ic.1.1 z hz _) (fun e => e.symm ▸ hz),r.elim (ic.1.1 z hz _) (fun e => e.symm ▸ hz)⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨w,v,hw⟩ := Q.total ha hb
    exact (eq z a b w ha hb h v).symm ▸ hw

theorem readGraphValue {V : Type*} [Nonempty V] {A : World V} (F : modelsZF A.r) (f x y) :
      graphValue A.r f x y ↔ A.r (A.pair x y) f := by
    constructor
    · rintro ⟨w,hw,k⟩
      exact (pairExists A.r F _ _).unique k (A.pairs _ _) ▸ hw
    · exact fun h => ⟨_,h,A.pairs _ _⟩

section Transfer
variable {N : Type v} [Nonempty M] [Nonempty N] {U : World N} {j : M ↪ N}
structure Inclusion (W : World M) (U : World N) (j : M ↪ N) : Prop where
  ground : modelsZF W.r
  outer : modelsZF U.r
  members : ∀ x z, U.r z (j x) ↔ ∃ y, W.r y x ∧ j y = z

namespace Inclusion
variable (J : Inclusion W U j)
include J

theorem mem (a b) : U.r (j a) (j b) ↔ W.r a b := by
  rw [J.members]
  simp

theorem pair (a b) : j (W.pair a b) = U.pair (j a) (j b) := by
  have two {x y t} (h : twoSet W.r x y t) : twoSet U.r (j x) (j y) (j t) := by
    intro z
    rw [J.members]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ((h w).mp hw).imp (congrArg j) (congrArg j)
    · rintro (rfl|rfl)
      · exact ⟨_,(h _).mpr (.inl rfl),rfl⟩
      · exact ⟨_,(h _).mpr (.inr rfl),rfl⟩
  obtain ⟨s,hs,t,ht,h⟩ := W.pairs a b
  exact (pairExists U.r J.outer _ _).unique ⟨_,two hs,_,two ht,two h⟩ (U.pairs _ _)

theorem gv (g a b) :
    graphValue U.r (j g) (j a) (j b) ↔ graphValue W.r g a b := by
  rw [readGraphValue J.outer,readGraphValue J.ground,← J.pair,J.mem]

theorem graph (he : graphOn W.r e γ) : graphOn U.r (j e) (j γ) := by
  have parts {z} (hz : U.r z (j e)) : ∃ i x, W.r i γ ∧ z = U.pair (j i) (j x) := by
    obtain ⟨w,hw,rfl⟩ := (J.members _ _).mp hz
    obtain ⟨i,hi,x,k⟩ := he.2 w hw
    exact ⟨i,x,hi,(congrArg j ((pairExists W.r J.ground _ _).unique k (W.pairs _ _))).trans (J.pair i x)⟩
  have inv {a b} (h : graphValue U.r (j e) a b) : ∃ i x, W.r i γ ∧ a = j i ∧ b = j x := by
    obtain ⟨z,hz,k⟩ := h
    obtain ⟨i,x,hi,rfl⟩ := parts hz
    exact ⟨i,x,hi,Arithmetic.coords J.outer k (U.pairs _ _)⟩
  have total (a) (ha : U.r a (j γ)) : ∃! b, graphValue U.r (j e) a b := by
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp ha
    obtain ⟨x,hx,uniq⟩ := he.1.2 i hi
    refine ⟨j x,(J.gv _ _ _).mpr hx,?_⟩
    intro b hb
    obtain ⟨k,y,_,_,rfl⟩ := inv hb
    exact congrArg j (uniq y ((J.gv _ _ _).mp hb))
  refine ⟨⟨fun a => ⟨fun h => (total a h).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨b,h⟩
    obtain ⟨i,x,hi,rfl,_⟩ := inv h
    exact (J.mem _ _).mpr hi
  · intro z hz
    obtain ⟨i,x,hi,rfl⟩ := parts hz
    exact ⟨_,(J.mem _ _).mpr hi,_,U.pairs _ _⟩

theorem index (a b z) : Index U (j p) (j a) (j b) (j z) ↔ Index W p a b z := by
  unfold Index
  rw [← J.pair,J.gv]

theorem max (a b t) : Maximum U.r (j a) (j b) (j t) ↔ Maximum W.r a b t := by
  simp only [Maximum,J.mem,EmbeddingLike.apply_eq_iff_eq]

theorem before (a b c d) : PairBefore U.r (j a) (j b) (j c) (j d) ↔ PairBefore W.r a b c d := by
  have pre {x y t} (m : Maximum U.r (j x) (j y) t) : ∃ s, j s = t :=
    m.elim (fun l => ⟨x,l.1.symm⟩) (fun l => ⟨y,l.1.symm⟩)
  constructor
  · rintro ⟨s,t,m,n,r⟩
    obtain ⟨i,rfl⟩ := pre m
    obtain ⟨k,rfl⟩ := pre n
    exact ⟨i,k,(J.max _ _ _).mp m,(J.max _ _ _).mp n,by simpa only [J.mem,EmbeddingLike.apply_eq_iff_eq] using r⟩
  · rintro ⟨s,t,m,n,r⟩
    exact ⟨j s,j t,(J.max _ _ _).mpr m,(J.max _ _ _).mpr n,by simpa only [J.mem,EmbeddingLike.apply_eq_iff_eq] using r⟩

theorem valuePreimage {g a z} (v : graphValue U.r (j g) a z) : ∃ x, j x = z := by
  obtain ⟨p,hp,_,_,t,ht,k⟩ := v
  obtain ⟨w,_,rfl⟩ := (J.members _ _).mp hp
  obtain ⟨u,_,rfl⟩ := (J.members _ _).mp ((k t).mpr (.inr rfl))
  obtain ⟨x,_,h⟩ := (J.members _ _).mp ((ht z).mpr (.inr rfl))
  exact ⟨x,h⟩

theorem localIndex (L : LocalIndex W p θ) : LocalIndex U (j p) (j θ) := by
  constructor
  · intro a b ha hb
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp ha
    obtain ⟨k,hk,rfl⟩ := (J.members _ _).mp hb
    obtain ⟨z,h⟩ := L.total i k hi hk
    exact ⟨j z,(J.index _ _ _).mpr h⟩
  intro a b z ha hb h w
  obtain ⟨c,hc,rfl⟩ := (J.members _ _).mp ha
  obtain ⟨d,hd,rfl⟩ := (J.members _ _).mp hb
  obtain ⟨y,rfl⟩ := J.valuePreimage h
  have pred := L.pred c d y hc hd ((J.index _ _ _).mp h)
  constructor
  · intro hw
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hw
    obtain ⟨i,k,hi,hk,r,g⟩ := (pred x).mp hx
    exact ⟨j i,j k,(J.mem _ _).mpr hi,(J.mem _ _).mpr hk,(J.before _ _ _ _).mpr r,(J.index _ _ _).mpr g⟩
  · rintro ⟨i,k,hi,hk,r,g⟩
    obtain ⟨l,hl,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨m,hm,rfl⟩ := (J.members _ _).mp hk
    obtain ⟨x,rfl⟩ := J.valuePreimage g
    exact (J.mem _ _).mpr ((pred x).mpr ⟨l,m,hl,hm,(J.before _ _ _ _).mp r,(J.index _ _ _).mp g⟩)

theorem compare {q} (L : LocalIndex W p θ) (R : LocalIndex U q (j θ)) {a b}
    (ha : W.r a θ) (hb : W.r b θ) (z) : Index W p a b z ↔ Index U q (j a) (j b) (j z) := by
  have eq := LocalIndex.agree J.outer (J.localIndex L) R
  have ia := (J.mem _ _).mpr ha
  have ib := (J.mem _ _).mpr hb
  constructor
  · intro h
    obtain ⟨w,hw⟩ := R.total _ _ ia ib
    exact (eq _ _ _ _ ia ib ((J.index _ _ _).mpr h) hw).symm ▸ hw
  · intro h
    obtain ⟨w,hw⟩ := L.total _ _ ha hb
    have e := j.injective (eq _ _ _ _ ia ib ((J.index _ _ _).mpr hw) h)
    exact e ▸ hw

omit J [Nonempty M] [Nonempty N] in
theorem bit {q K Δ} (T : Table W p δ) (Q : Table U q Δ) (inc : setIncl W.r θ δ)
    (cl : ClosedAt W p θ) (cmp : ∀ a b z, W.r a θ → W.r b θ →
      (Index W p a b z ↔ Index U q (j a) (j b) (j z)))
    (agree : ∀ z, W.r z θ → (W.r z H ↔ U.r (j z) K)) {i k}
    (hg : W.r γ θ) (hi : W.r i θ) (hk : W.r k θ) :
    Bit W p H γ i k ↔ Bit U q K (j γ) (j i) (j k) := by
  obtain ⟨w,hw,wd⟩ := T.total (inc _ hi) (inc _ hk)
  have wt := (cl _ _ _ hw).mpr ⟨hi,hk⟩
  obtain ⟨z,hz,_⟩ := T.total (inc _ hg) wd
  have zt := (cl _ _ _ hz).mpr ⟨hg,wt⟩
  have u := (cmp _ _ _ hi hk).mp hw
  have v := (cmp _ _ _ hg wt).mp hz
  constructor
  · rintro ⟨y,⟨x,hx,hy⟩,mem⟩
    obtain rfl := T.unique hx hw
    obtain rfl := T.unique hy hz
    exact ⟨_,⟨_,u,v⟩,(agree _ zt).mp mem⟩
  · rintro ⟨y,⟨x,hx,hy⟩,mem⟩
    obtain rfl := Q.unique hx u
    obtain rfl := Q.unique hy v
    exact ⟨_,⟨_,hw,hz⟩,(agree _ zt).mpr mem⟩

theorem recover {q K m f c}
    (bits : ∀ i k, (W.r i γ ∨ i = γ) → (W.r k γ ∨ k = γ) →
      (Bit W p H γ i k ↔ Bit U q K (j γ) (j i) (j k)))
    (l : Decode W p H γ n e b) (r : Decode U q K (j γ) m f c) :
    j n = m ∧ j e = f ∧ j b = c := by
  obtain ⟨ng,_,arity,he,ce,body⟩ := l
  obtain ⟨_,_,ar,hf,cf,bd⟩ := r
  have eqn := (ar (j n) ((J.mem _ _).mpr ng)).mp
    ((bits _ _ (.inr rfl) (.inl ng)).mp ((arity n ng).mpr rfl))
  have collapse : Collapse.equation U.r (fun i => U.r i (j γ)) (Bit U q K (j γ))
      (graphValue U.r (j e)) := by
    intro a y ev z
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp (((J.graph he).1.1 a).mpr ⟨y,ev⟩)
    obtain ⟨x,rfl⟩ := J.valuePreimage ev
    have h := ce i x ((J.gv _ _ _).mp ev)
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := (J.members _ _).mp hz
      obtain ⟨k,hk,u,g⟩ := (h t).mp ht
      exact ⟨j k,(J.mem _ _).mpr hk,(bits _ _ (.inl hk) (.inl hi)).mp u,(J.gv _ _ _).mpr g⟩
    · rintro ⟨k,hk,u,g⟩
      obtain ⟨s,hs,rfl⟩ := (J.members _ _).mp hk
      obtain ⟨t,rfl⟩ := J.valuePreimage g
      exact (J.mem _ _).mpr ((h t).mpr ⟨s,hs,(bits _ _ (.inl hs) (.inl hi)).mpr u,(J.gv _ _ _).mp g⟩)
  have eq := collapseUnique J.outer (J.graph he) hf collapse cf
  refine ⟨eqn,eq,?_⟩
  subst f
  apply setExt J.outer
  intro y
  rw [bd]
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (J.members _ _).mp hy
    obtain ⟨i,hi,u,g⟩ := (body x).mp hx
    exact ⟨j i,(J.mem _ _).mpr hi,(bits _ _ (.inl hi) (.inr rfl)).mp u,(J.gv _ _ _).mpr g⟩
  · rintro ⟨i,hi,u,g⟩
    obtain ⟨k,hk,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨x,rfl⟩ := J.valuePreimage g
    exact (J.mem _ _).mpr ((body x).mpr ⟨k,hk,(bits _ _ (.inl hk) (.inr rfl)).mpr u,(J.gv _ _ _).mp g⟩)

end Inclusion
end Transfer

theorem absolute : Expected.absolute.{u,v} := by
  intro M N _ _ W U Z Y j hj θ δ Δ p q it iu inc sub T Q
  have J : Inclusion W U j := ⟨fun _ h => Z _ (.inr h),fun _ h => Y _ (.inr h),hj⟩
  have ot := (cardinalOfInacc it).1.1
  have L := T.localIndex ot inc
  have R := Q.localIndex (cardinalOfInacc iu).1.1 sub
  have cmp : ∀ a b z, W.r a θ → W.r b θ →
      (Index W p a b z ↔ Index U q (j a) (j b) (j z)) :=
    fun _ _ z ha hb => J.compare L R ha hb z
  refine ⟨cmp,?_⟩
  intro H K agree γ n e b m f c hg l r
  have incl (x) (h : W.r x γ ∨ x = γ) := h.elim (ot.1 γ hg x) (fun e => e.symm ▸ hg)
  exact J.recover (fun i k hi hk => Inclusion.bit T Q inc (T.closed Z it inc) cmp agree hg
    (incl i hi) (incl k hk)) l r


/-- The archive can be read using the internal ordinal charts from the
type hierarchy. The set p supplies every pair value on its domain. -/
theorem Table.chart (T : Table W p δ) : Raw.Chart W p δ := by
  obtain ⟨C,h⟩ := T
  apply Raw.chartOf (C := C) rfl
  intro x y z
  simp only [Raw.Code,exists_eq_left]
  exact (h _ _ _).trans ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨x.property,y.property,e⟩⟩

theorem decodeCut [Nonempty M] (Z : SetTheory.models W.r Core.ZFC)
    (T : Table W p δ) (it : Inacc W θ) (inc : setIncl W.r θ δ) (hg : W.r γ θ)
    {K} (cut : ∀ z, W.r z K ↔ W.r z H ∧ W.r z θ) (d : Decode W p H γ n e b) :
    Decode W p K γ n e b := by
  have cl := T.closed Z it inc
  have ot := (cardinalOfInacc it).1.1
  have bit {i k} (hi : W.r i θ) (hk : W.r k θ) : Bit W p K γ i k ↔ Bit W p H γ i k := by
    constructor
    · rintro ⟨z,t,hz⟩
      exact ⟨z,t,((cut z).mp hz).1⟩
    · rintro ⟨z,⟨w,s,t⟩,hz⟩
      exact ⟨z,⟨w,s,t⟩,(cut z).mpr ⟨hz,(cl _ _ _ t).mpr ⟨hg,(cl _ _ _ s).mpr ⟨hi,hk⟩⟩⟩⟩
  obtain ⟨ng,m,a,g,c,r⟩ := d
  have sub := ot.1 γ hg
  refine ⟨ng,(bit hg hg).mpr m,fun k h => (bit hg (sub _ h)).trans (a k h),g,?_,?_⟩
  · intro i x h z
    have hi := sub i ((g.1.1 _).mpr ⟨_,h⟩)
    rw [c i x h]
    exact exists_congr fun k => and_congr_right fun hk =>
      and_congr_left' (bit (sub k hk) hi).symm
  · intro x
    rw [r]
    exact exists_congr fun i => and_congr_right fun hi =>
      and_congr_left' (bit (sub i hi) hg).symm

section Formulas
open D01_09c2.Uniform
variable {α : Type}

theorem uniformIndex (p i k z : α) :
    U.{u} (fun W s => Index W (s p) (s i) (s k) (s z)) :=
  (uCode p i k z).congr fun _ _ _ => by simp [Raw.Code,Index]

theorem uniformBit (p H γ i k : α) :
    U.{u} (fun W s => Bit W (s p) (s H) (s γ) (s i) (s k)) := by
  unfold Bit Triple
  repeat' first | refine uniformIndex _ _ _ _ | refine Uniform.mem _ _ | apply U.ex | apply U.and

theorem uniformDecode (p H γ n e b : α) :
    U.{u} (fun W s => Decode W (s p) (s H) (s γ) (s n) (s e) (s b)) := by
  unfold Decode Collapse.equation
  repeat' first
    | refine uniformBit _ _ _ _ _
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.gv _ _ _
    | refine Uniform.graph _ _
    | apply U.all
    | apply U.ex
    | apply U.imp
    | apply U.iff
    | apply U.and

end Formulas

/-- Iterating the table on any nonempty tuple bounds every coordinate.
For lists one may use the length as the first coordinate. -/
theorem tupleBounds [Nonempty M] (F : modelsZF W.r) (C : Coding W.r δ)
    (ct : ∀ a b z, Index W p a b z ↔
      ∃ (ha : W.r a δ) (hb : W.r b δ), (C.pair ⟨a,ha⟩ ⟨b,hb⟩).val = z)
    (cl : ClosedAt W p θ) (m : ℕ) (x : Fin (m+1) → Below W.r δ) :
    (∀ i, W.r (x i).val (tuple C.pair m x).val ∨ (x i).val = (tuple C.pair m x).val) ∧
    (W.r (tuple C.pair m x).val θ ↔ ∀ i, W.r (x i).val θ) := by
  have T : Table W p δ := ⟨C,ct⟩
  have od := (ordinalRealize W.r (fun _ => δ) ()).2.1.mp C.ord
  induction m with
  | zero =>
    simp [PreExtender.tuple,Fin.forall_fin_one]
  | succ m ih =>
    let y := fun i : Fin (m+1) => x i.castSucc
    let a := tuple C.pair m y
    let b := x (Fin.last (m+1))
    have code : Index W p a.val b.val (C.pair a b).val :=
      (ct _ _ _).mpr ⟨a.property,b.property,rfl⟩
    obtain ⟨l,r⟩ := T.dominate F _ _ _ code
    obtain ⟨bounds,cut⟩ := ih y
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · exact r
      change W.r (y k).val (C.pair a b).val ∨ (y k).val = (C.pair a b).val
      have h : W.r (y k).val a.val ∨ (y k).val = a.val := bounds k
      rcases h with h|h
      · exact .inl (l.elim (fun g => (ordMember od (C.pair a b).property).1 _ g _ h) (fun g => g ▸ h))
      · rw [h]
        exact l
    · change W.r (C.pair a b).val θ ↔ _
      rw [cl _ _ _ code]
      constructor
      · rintro ⟨ha,hb⟩ i
        exact Fin.lastCases hb (fun k => cut.mp ha k) i
      · exact fun h => ⟨cut.mpr (fun i => h i.castSucc),h _⟩

end PC2D1.FND06.TypeArchive
