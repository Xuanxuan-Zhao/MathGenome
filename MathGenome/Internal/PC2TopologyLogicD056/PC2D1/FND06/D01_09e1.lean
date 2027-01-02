import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c3
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.D01_09e1
open PreExtender TypeRecords LiftData D01_09c2 TypeArchive
universe u
set_option maxHeartbeats 1200000
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {H : {A // Hierarchy W A}} {A k s t κ b f η l n d p x a : M}

theorem available : Expected.available.{u} := by
  intro M _ W Z
  obtain ⟨φ,h⟩ := D01_09c2.uniform.{u}
  obtain ⟨B,hB,hφ⟩ := h W Z
  exact ⟨⟨B,hB⟩,φ,hφ⟩

theorem zfc (h : assumptions W P A) : SetTheory.models W.r Core.ZFC :=
  h.2.2.2.2.2.2.2.1.1.1

theorem zf (h : assumptions W P A) : modelsZF W.r := fun _ r => zfc h _ (.inr r)

theorem ord {i} (h : IsOrdinal W.r i) : isOrdSet W.r i :=
  (ordinalRealize W.r (fun _ => i) ()).2.1.mp h

theorem witnessOrd (h : witness W P H k f κ b η) : isOrdSet W.r η := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := h
  exact ord r.2.2.1.1

theorem heightUnique (F : modelsZF W.r) {ν} (h : height W P H k s t κ b f η)
    (g : height W P H k s t κ b f ν) : η = ν := by
  rcases (ordinalComparison W.r F η ν (witnessOrd h.2.1) (witnessOrd g.2.1)).1 with e|e|e
  · exact (g.2.2 _ e h.2.1).elim
  · exact e
  · exact (h.2.2 _ e g.2.1).elim

section
variable {α : Type} (Z : SetTheory.models W.r Core.ZFC)
include Z

theorem dReal (h : Defined W H) (i j n x k b : α) :
    D W.r (fun s => Internal.Realizes W H.val (s i) (s j) (s n) (s x) (s k) (s b)) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨q,hq⟩ := Uniform.uReal.{u} (0 : Fin 8) 1 2 3 4 5 6 7
  have e : D W.r (fun s : α → M => ∃ l d, Core.satisfies W.r φ ![s i,l,d] ∧
      Uniform.Real W l d (s i) (s j) (s n) (s x) (s k) (s b)) := by
    apply D.ex
    apply D.ex
    apply D.and
    · exact ⟨_,inferInstance,φ,![.inl (some (some i)),.inl (some none),.inl none],fun _ => by
        apply iff_of_eq; congr 1; funext r; fin_cases r <;> rfl⟩
    · exact ⟨_,inferInstance,q,![.inl (some none),.inl none,.inl (some (some i)),
        .inl (some (some j)),.inl (some (some n)),.inl (some (some x)),
        .inl (some (some k)),.inl (some (some b))],fun s => hq W Z _⟩
  apply e.cong
  intro s
  constructor
  · rintro ⟨l,d,v,r⟩
    obtain ⟨rfl,rfl⟩ := (hφ _ r.2.2.1.1 _ _).mp v
    exact (Uniform.real_iff (A := H.val) (η := s i) (L := (H.val (s i)).lower) (D := (H.val (s i)).elastic) rfl).mp r
  · intro r
    exact ⟨_,_,(hφ _ r.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,(Uniform.real_iff (A := H.val) (η := s i) (L := (H.val (s i)).lower) (D := (H.val (s i)).elastic) rfl).mpr r⟩

omit Z in
theorem dGraph (f n : α) : D W.r (fun s => graphOn W.r (s f) (s n)) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,fun i => .inl (if i then f else n),
    fun _ => (graphFormulas W.r _ true false false).2.2.1⟩

omit Z in
theorem dSucc (i j : α) : D W.r (fun s => Internal.Succ W (s i) (s j)) := by
  unfold Internal.Succ
  repeat' first | refine D.mem _ _ _ | refine deq _ _ _ | apply D.all | apply diff | apply dor

theorem dData (S k f l d : α) :
    D W.r (fun s => dataSlots W (s S) (s k) (s f) (s l) (s d)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have e : D W.r (fun s => Internal.NatCode W (s k) ∧ graphOn W.r (s f) (s k) ∧
      Internal.Succ W (s k) (s l) ∧ Internal.Vec W (s l) (s d) ∧
      (∃ i, i = W.num 0 ∧ Internal.Get W (s d) i (s S)) ∧
      ∀ i, W.r i (s k) → ∃ j a z, Internal.Succ W i j ∧ graphValue W.r (s f) i a ∧
        z = W.pair i a ∧ Internal.Get W (s d) j z) := by
    repeat' first | refine dNat W _ | refine dGraph _ _ | refine dSucc _ _ | refine dVec F _ _
                  | refine dzero W _ | refine dGet F _ _ _ | refine graphD _ _ _ _
                  | refine dpair F _ _ _ | refine D.mem _ _ _ | apply D.ex | apply D.all | apply D.imp | apply D.and
  exact e.cong fun s => by simp [dataSlots]

theorem dInitial (l n p : α) : D W.r (fun s => initialSlots W (s l) (s n) (s p)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  unfold initialSlots
  repeat' first | refine dInj F _ _ _ | refine dGet F _ _ _ | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.and

theorem dW (h : Defined W H) (P : Data M) (k : M) (i j u v : α) :
    D W.r (fun s => witness W P H k (s i) (s u) (s v) (s j)) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have e : D W.r (fun s : Fin 7 → M => ∃ l n d p x a,
      dataSlots W (s 0) (s 1) (s 2) l d ∧ Internal.Succ W l n ∧
      initialSlots W l n p ∧ Internal.Match W l p d x ∧ Internal.Get W x l a ∧
      W.r (s 3) a ∧ inV W (s 0) a ∧ Internal.Realizes W H.val (s 4) (s 3) n x (s 5) (s 6)) := by
    unfold Internal.Match
    repeat' first | refine dData Z _ _ _ _ _ | refine dSucc _ _ | refine dInitial Z _ _ _
                  | refine dGet F _ _ _ | refine D.mem _ _ _ | refine dInV F _ _
                  | refine dReal Z h _ _ _ _ _ _ | apply D.ex | apply D.all | apply D.imp | apply D.and
  exact e.sub ![.inr P.S,.inr k,.inl i,.inr P.δ,.inl j,.inl u,.inl v]

theorem dWitness (h : Defined W H) (P : Data M) (k κ b : M) :
    Def₂ W.r (fun f => witness W P H k f κ b) := by
  intro α i j
  exact (dW Z h P k (0 : Fin 4) 1 2 3).sub ![.inl i,.inl j,.inr κ,.inr b]

end

theorem omega (h : assumptions W P A) : Omega.leastInductive W.r P.ω :=
  h.2.2.2.2.2.2.2.1.1.2.1

theorem filters (h : assumptions W P A) :
    Homogeneity.filterData W.r P.ω P.Y P.γ P.S P.δPlus P.μ :=
  h.2.2.2.2.2.2.2.1.2.1

omit [Nonempty M] in
theorem vals {g i j} (r : graphOn W.r f k) (h : graphValue W.r f i g)
    (t : graphValue W.r f i j) : g = j :=
  (r.1.2 i ((r.1.1 i).mpr ⟨_,h⟩)).unique h t

theorem graphSub {g} (F : modelsZF W.r) (r : graphOn W.r f k)
    (h : ∀ i, W.r i k → ∀ y, graphValue W.r f i y → graphValue W.r g i y) :
    setIncl W.r f g := by
  intro z hz
  obtain ⟨i,hi,y,q⟩ := r.2 z hz
  obtain ⟨w,hw,p⟩ := h i hi y ⟨z,hz,q⟩
  rwa [(pairExists W.r F _ _).unique q p]

omit [Nonempty M] in
theorem gvSub {g i y} (h : setIncl W.r f g) (v : graphValue W.r f i y) :
    graphValue W.r g i y := by
  obtain ⟨z,hz,p⟩ := v
  exact ⟨z,h _ hz,p⟩

theorem syncSub {q q' k' s' t'} (F : modelsZF W.r)
    (h : sync W P k s t q) (g : sync W P k' s' t' q')
    (a : setIncl W.r s s') (b : setIncl W.r t t') (e : setIncl W.r k k') :
    setIncl W.r q q' := by
  apply graphSub F h.2.2.1.1
  intro i hi y v
  obtain ⟨x,z,r,u,w⟩ := h.2.2.2 i hi
  obtain ⟨x',z',r',u',w'⟩ := g.2.2.2 i (e i hi)
  obtain rfl := vals g.1.1 (gvSub a r) r'
  obtain rfl := vals g.2.1.1 (gvSub b u) u'
  rwa [vals h.2.2.1.1 v w]

theorem syncEq {q q'} (F : modelsZF W.r)
    (h : sync W P k s t q) (g : sync W P k s t q') : q = q' :=
  setExt F fun _ => ⟨syncSub F h g (fun _ => id) (fun _ => id) (fun _ => id) _,
    syncSub F g h (fun _ => id) (fun _ => id) (fun _ => id) _⟩

theorem sectionSet (h : assumptions W P A) (k s t : M) :
    ∃ B, ∀ f, W.r f B ↔ sectionMem W P k s t f := by
  by_cases e : W.r k P.ω ∧ ∃ q, sync W P k s t q
  · obtain ⟨hk,q,r⟩ := e
    obtain ⟨⟨D,g,d⟩,u⟩ := filters h
    obtain ⟨U,v⟩ := (d.1.2 q ((g q).mpr ⟨_,hk,r.2.2.1⟩)).exists
    obtain ⟨B,m,_⟩ := (u _ hk _ r.2.2.1 _ v).2.1
    refine ⟨B,fun f => (m f).trans ⟨fun z => ⟨hk,z.1,q,r,z.2⟩,?_⟩⟩
    rintro ⟨_,hf,q',r',w⟩
    obtain rfl := syncEq (zf h) r r'
    exact ⟨hf,w⟩
  · exact ⟨W.num 0,fun f => iff_of_false (W.zero _) fun ⟨hk,_,q,r,_⟩ => e ⟨hk,q,r⟩⟩

theorem minimal (h : assumptions W P A) (dh : Defined W H)
    (hf : sectionMem W P k s t f) (r : witness W P H k f κ b η) :
    ∃ ν, height W P H k s t κ b f ν ∧ (W.r ν η ∨ ν = η) := by
  have d := (dWitness (zfc h) dh P k κ b true false).sub
    (fun i => if i then .inr f else .inl ())
  obtain ⟨ν,o,w,m⟩ := (least (zf h) (P := witness W P H k f κ b) d ⟨η,witnessOrd r,r⟩).exists
  refine ⟨ν,⟨hf,w,m⟩,?_⟩
  rcases (ordinalComparison W.r (zf h) ν η o (witnessOrd r)).1 with e|e|e
  · exact .inl e
  · exact .inr e
  · exact (m η e r).elim

theorem graphs : Expected.graphs.{u} := by
  intro M _ W P H dh A h k s t κ b
  have F := zf h
  have ex : ∀ f, sectionMem W P k s t f → (∃ η, witness W P H k f κ b η) →
      ∃ η, height W P H k s t κ b f η := by
    rintro f hf ⟨η,r⟩
    obtain ⟨ν,w,_⟩ := minimal h dh hf r
    exact ⟨_,w⟩
  refine ⟨?_,ex⟩
  obtain ⟨B,hB⟩ := sectionSet h k s t
  have dr : Def₂ W.r (fun f => witness W P H k f κ b) := dWitness (zfc h) dh P k κ b
  obtain ⟨d,hd⟩ := cutSet F B (P := fun f => ∃ η, witness W P H k f κ b η)
    (D.ex (dr (some ()) none))
  have eq (f) : W.r f d ↔ ∃ η, height W P H k s t κ b f η := by
    rw [hd,hB]
    exact ⟨fun r => ex f r.1 r.2,fun ⟨η,r⟩ => ⟨r.1,η,r.2.1⟩⟩
  obtain ⟨n,q,v,hq⟩ := D.binary (R := fun f => Least W.r (witness W P H k f κ b))
    (leastDef (E := W.r) (R := fun f => witness W P H k f κ b) dr true false)
  have iff (f η) : (W.r f d ∧ instanceRel W.r q v f η) ↔ height W P H k s t κ b f η := by
    rw [hq,eq]
    exact ⟨fun ⟨⟨_,r⟩,_,w⟩ => ⟨r.1,w⟩,fun r => ⟨⟨_,r⟩,witnessOrd r.2.1,r.2⟩⟩
  obtain ⟨g,hg,e⟩ := (exactGraph W.r F q v d (by
    intro f hf
    obtain ⟨η,r⟩ := (eq f).mp hf
    exact ⟨η,((iff f η).mpr r).2,fun y hy => heightUnique F ((iff f y).mp ⟨hf,hy⟩) r⟩)).exists
  exact ⟨g,d,hg,fun f η => (e f η).trans (iff f η)⟩

theorem cutEq {g i u v} (F : modelsZF W.r) (r : graphOn W.r g i)
    (a : Homogeneity.cut W.r g k u) (b : Homogeneity.cut W.r g k v) : u = v := by
  have sub {u v} (a : Homogeneity.cut W.r g k u) (b : Homogeneity.cut W.r g k v) :
      setIncl W.r u v := by
    apply graphSub F a.1
    intro j hj y w
    obtain ⟨z,hz⟩ := (b.1.1.2 _ hj).exists
    rwa [vals r (gvSub a.2 w) (gvSub b.2 hz)]
  exact setExt F fun _ => ⟨sub a b _,sub b a _⟩

theorem pull {i u v q U} {R : M → Prop} (h : assumptions W P A)
    (hi : W.r i P.ω) (sq : sync W P i u v q) (mu : graphValue W.r P.μ q U)
    (le : k = i ∨ W.r k i) (cs : Homogeneity.cut W.r u k s) (ct : Homogeneity.cut W.r v k t)
    (large : almost W P k s t R) :
    ∃ C, W.r C U ∧ ∀ g, W.r g C → ∃ f, Homogeneity.cut W.r g k f ∧ sectionMem W P k s t f ∧ R f := by
  obtain ⟨hk,r,V,B,sr,mv,hB,ok⟩ := large
  rcases le with rfl|lt
  · have es := cutEq (zf h) sq.1.1 cs ⟨sq.1.1,fun _ => id⟩
    have et := cutEq (zf h) sq.2.1.1 ct ⟨sq.2.1.1,fun _ => id⟩
    subst s t
    obtain rfl := syncEq (zf h) sq sr
    obtain ⟨D,_,g⟩ := (filters h).1
    obtain rfl := vals g mu mv
    exact ⟨B,hB,fun f hf => ⟨_,⟨(ok f hf).1.2.1.1,fun _ => id⟩,ok f hf⟩⟩
  have sub := syncSub (zf h) sr sq cs.2 ct.2 (((omegaOrder W.r (zf h) _ (omega h)).2 i hi).1 k lt)
  have push := ((filters h).2 _ hi _ sq.2.2.1 _ mu).2.2 _ lt r ⟨sr.2.2.1.1,sub⟩ V mv
  obtain ⟨C,hC,e⟩ := (push B (fun f hf => (ok f hf).1.2.1)).mp hB
  refine ⟨C,hC,fun g hg => ?_⟩
  obtain ⟨f,hf,m⟩ := ((e g).mp hg).2
  exact ⟨_,hf,ok f m⟩

theorem transitive : Expected.transitive.{u} := by
  intro M _ W P H A h i a c σ z j d e τ y k s t κ b x w
  obtain ⟨top,_,ji,ad,ce,hi,q,U,B,sq,mu,hB,ok⟩ := x
  obtain ⟨_,bot,kj,ds,et,hw⟩ := w
  obtain ⟨C,hC,r⟩ := pull h hi sq mu ji ad ce hw
  obtain ⟨X,_,filt,_⟩ := ((filters h).2 _ hi _ sq.2.2.1 _ mu).1
  obtain ⟨L,hL,he⟩ := filt.1.1.2.2.2 B C hB hC
  refine ⟨top,bot,?_,⟨ds.1,fun _ v => ad.2 _ (ds.2 _ v)⟩,⟨et.1,fun _ v => ce.2 _ (et.2 _ v)⟩,
    hi,q,U,L,sq,mu,hL,?_⟩
  · rcases kj with rfl|lt
    · exact ji
    rcases ji with rfl|lt'
    · exact .inr lt
    exact .inr (((omegaOrder W.r (zf h) _ (omega h)).2 i hi).1 j lt' k lt)
  intro g hg
  obtain ⟨gb,gc⟩ := (he _).mp hg
  obtain ⟨sec,f,ν,η,cf,hn,hm,lt⟩ := ok _ gb
  obtain ⟨f',cf',_,u,η',θ,cu,hm',ho,lt'⟩ := r _ gc
  obtain rfl := cutEq (zf h) sec.2.1.1 cf cf'
  obtain rfl := heightUnique (zf h) hm hm'
  exact ⟨sec,u,ν,θ,⟨cu.1,fun _ v => cf.2 _ (cu.2 _ v)⟩,hn,ho,(witnessOrd ho.2.1).1 _ lt' _ lt⟩

theorem succEq {m} (F : modelsZF W.r) (h : Internal.Succ W k l)
    (g : Internal.Succ W k m) : l = m := setExt F fun i => (h i).trans (g i).symm

theorem atZero (F : modelsZF W.r) (kl : Internal.Succ W k l) (ds : dataSlots W P.S k f l d)
    (ip : initialSlots W l n p) (mt : Internal.Match W l p d x) :
    Internal.Get W x (W.num 0) P.S := by
  obtain ⟨o,ho,hk⟩ := natFacts F ds.1
  obtain ⟨z,hz,empty⟩ := ho.1.1
  have ez : z = W.num 0 := setExt F fun i => iff_of_false (empty i) (W.zero i)
  subst z
  have zl : W.r (W.num 0) l := by
    rcases ((omegaOrder W.r F o ho).2 k hk).2.2.2.1 _ hz with h|h|h
    · exact (kl _).mpr (.inl h)
    · exact (kl _).mpr (.inr h)
    · exact (W.zero _ h).elim
  obtain ⟨j,y,r,g,t⟩ := mt _ zl
  rw [getUnique F r (ip.2 _ zl),getUnique F g ds.2.2.2.2.1] at t
  exact t

theorem second : Expected.second.{u} := by
  intro M _ W P H dh A h k s t κ b l n r τ d sup kl fl adm low saysHigh
  have F := zf h
  obtain ⟨ln,p,ip,sr⟩ := fl
  obtain ⟨q,iq,lo⟩ := low
  obtain ⟨hk,u,U,B,su,mu,hB,ok⟩ := sup.2
  have step (f) (hf : W.r f B) : ∃ ν η, height W P H k s t τ d f ν ∧
      height W P H k s t κ b f η ∧ W.r ν η := by
    obtain ⟨sec,η,ht⟩ := ok f hf
    obtain ⟨l',n',v,p',x,a,ds,ln',ip',mt,_,_,_,real⟩ := ht.2.1
    obtain rfl := succEq F kl ds.2.2.1
    obtain rfl := succEq F ln ln'
    have eq : p = p' := by
      apply vecExt F ip.1.1 ip.1.2.2.1 ip'.1.2.2.1
      exact fun i hi => ⟨i,ip.2 _ hi,ip'.2 _ hi⟩
    subst p'
    obtain ⟨r',sr',rv⟩ := subtuple W (zfc h) _ _ _ _ _ _ _ _ _ _ real ip.1 ds.2.2.2.1 mt
    have er : r = r' := setExt F fun i => Set.ext_iff.mp (sr.trans sr'.symm) i
    subst r'
    obtain ⟨ξ,z,lt,rz,mz⟩ := lowerInternal W (zfc h) _ H.property _ _ real.2.2.1.1
      _ _ _ _ _ _ _ _ rv lo
    obtain ⟨y,gy,_⟩ := rz.2.2.2.1.2.2 l ((ln l).mpr (.inr rfl))
    obtain ⟨dy,sy⟩ := saysHigh ξ z rz y P.S gy (atZero F kl ds iq mz)
    have wit : witness W P H k f τ d ξ := ⟨l,n,v,q,z,y,ds,ln,iq,mz,gy,dy,sy,rz⟩
    obtain ⟨ν,hν,e⟩ := minimal h dh sec wit
    exact ⟨ν,η,hν,ht,e.elim (fun v => (witnessOrd ht.2.1).1 ξ lt ν v) (fun v => v.symm ▸ lt)⟩
  have sw : supported W P H k s t τ d := by
    refine ⟨⟨l,n,kl,ln,adm⟩,hk,u,U,B,su,mu,hB,fun f hf => ?_⟩
    obtain ⟨ν,_,hν,_⟩ := step f hf
    exact ⟨hν.1,ν,hν⟩
  refine ⟨sw,sup,.inl rfl,⟨su.1.1,fun _ => id⟩,⟨su.2.1.1,fun _ => id⟩,
    hk,u,U,B,su,mu,hB,fun f hf => ?_⟩
  obtain ⟨ν,η,hν,hη,lt⟩ := step f hf
  exact ⟨hν.1,f,ν,η,⟨hν.1.2.1.1,fun _ => id⟩,hν,hη,lt⟩

open private decideSide smaller realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

theorem sameTests {X U δ lam : M} (Z : SetTheory.models W.r Core.ZFC)
    (init : isInitial W.r lam) (lt : W.r δ lam) (u : Core.powerUltrafilter W.r X U)
    (c : Core.kappaComplete W.r lam X U) {R : M → M → Prop} (dr : Def₂ W.r R) :
    ∃ B, W.r B U ∧ ∀ i, W.r i δ → ∀ x y, W.r x B → W.r y B → (R i x ↔ R i y) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  let T (i b : M) := W.r b U ∧ ((∀ x, W.r x b ↔ W.r x X ∧ R i x) ∨
      (∀ x, W.r x b ↔ W.r x X ∧ ¬ R i x))
  have dt : D W.r (fun s : Bool → M => T (s true) (s false)) := by
    unfold T
    repeat' first | refine dparam _ _ | refine D.mem _ _ _ | refine dr _ _
                  | apply D.all | apply D.and | apply dor | apply diff | apply D.neg
  obtain ⟨n,q,v,hq⟩ := D.binary (R := T) dt
  have fn (i) (_ : W.r i δ) : ∃! b, instanceRel W.r q v i b := by
    simp only [hq]
    obtain ⟨a,ha⟩ := cutSet F X (P := R i) ((dr true false).sub
      (fun j => if j then .inr i else .inl ()))
    have ex : ∃ b, T i b := by
      by_cases h : W.r a U
      · exact ⟨a,h,.inl ha⟩
      obtain ⟨b,hb,h⟩ := decideSide F u (fun x hx => ((ha x).mp hx).1) h
      exact ⟨b,hb,.inr fun x => by rw [h,ha]; tauto⟩
    obtain ⟨b,hb,rb⟩ := ex
    refine ⟨b,⟨hb,rb⟩,?_⟩
    rintro d ⟨hd,rd⟩
    obtain ⟨e,he,re⟩ := u.1.1.2.2.2 d b hd hb
    obtain ⟨x,hx⟩ := u.1.2 e he
    obtain ⟨xd,xb⟩ := (re x).mp hx
    rcases rd with r|r <;> rcases rb with s|s
    · exact setExt F fun t => (r t).trans (s t).symm
    · exact (((s x).mp xb).2 ((r x).mp xd).2).elim
    · exact (((r x).mp xd).2 ((s x).mp xb).2).elim
    · exact setExt F fun t => (r t).trans (s t).symm
  obtain ⟨g,hg,vg⟩ := (exactGraph W.r F q v δ fn).exists
  simp only [hq] at vg
  obtain ⟨a,ha,_⟩ := existsRange W.r F g
  have sub : Core.boolSubset W.r a U := by
    intro b hb
    obtain ⟨j,h⟩ := (ha b).mp hb
    exact ((vg j b).mp h).2.1
  obtain ⟨B,hB,r⟩ := c a sub (smaller F (Z _ (.inl rfl)) init lt (rangeInj F (ordMember init.1 lt) hg ha))
  refine ⟨B,hB,?_⟩
  intro j hj x y hx hy
  obtain ⟨b,hb⟩ := (hg.1.1 j).mp hj
  have ba := (ha b).mpr ⟨j,hb⟩
  have xb := ((r x).mp hx).2 b ba
  have yb := ((r y).mp hy).2 b ba
  rcases ((vg j b).mp hb).2.2 with e|e
  · exact iff_of_true ((e _).mp xb).2 ((e _).mp yb).2
  · exact iff_of_false ((e _).mp xb).2 ((e _).mp yb).2

section
variable (F : modelsZF W.r)
include F

theorem snoc (hn : Internal.NatCode W n) (s : Internal.Succ W n l)
    (v : Internal.Vec W n x) (a : M) :
    ∃ z, Internal.Vec W l z ∧ Internal.Get W z n a ∧
      ∀ i, W.r i n → ∀ y, Internal.Get W x i y → Internal.Get W z i y := by
  obtain ⟨o,ho,no⟩ := natFacts F hn
  have facts := omegaOrder W.r F o ho
  suffices ∀ k, W.r k o → ∀ l x a, Internal.Succ W k l → Internal.Vec W k x →
      ∃ z, Internal.Vec W l z ∧ Internal.Get W z k a ∧
        ∀ i, W.r i k → ∀ y, Internal.Get W x i y → Internal.Get W z i y from
    this n no l x a s v
  refine setInduction F ?_ ?_
  · repeat' first | refine dGet F _ _ _ | refine dVec F _ _ | refine dparam _ _
                  | refine dSucc _ _ | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk m t b km vt
  obtain ⟨g,hg,sg⟩ := vt
  rcases sg _ _ _ hg with ⟨rfl,rfl⟩|⟨j,u,w,jk,rfl,hw⟩
  · exact ⟨_,vecCons F km b ⟨g,hg,sg⟩,deriveAtom (fun _ => ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩),
      fun i hi => (W.zero i hi).elim⟩
  have lt := (jk j).mpr (.inr rfl)
  obtain ⟨z,vz,gz,pres⟩ := ih j lt (facts.1 _ hk _ lt) k w b jk ⟨g,hw,sg⟩
  refine ⟨_,vecCons F km u vz,getCons F jk u gz,?_⟩
  intro i hi y gy
  rcases (facts.2 i (facts.1 _ hk _ hi)).2.2.1 with e|⟨r,_,ri⟩
  · have eq : i = W.num 0 := setExt F fun t => iff_of_false (e t) (W.zero t)
    subst i
    have yu := getUnique F gy (show Internal.Get W (W.pair u w) (W.num 0) u from
      deriveAtom (fun _ => ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩))
    exact deriveAtom fun _ => ⟨_,_,rfl,.inl ⟨rfl,yu⟩⟩
  have rj : W.r r j := by
    rcases (jk r).mp ((facts.2 k hk).1 i hi r ((ri r).mpr (.inr rfl))) with h|h
    · exact h
    subst r
    obtain rfl := succEq F ri jk
    exact (irreflSet F _ hi).elim
  exact getCons F ri u (pres r rj y (getTail F ri gy))

theorem indices (hn : Internal.NatCode W n) :
    ∃ p, Internal.Vec W n p ∧ ∀ i, W.r i n → Internal.Get W p i i := by
  obtain ⟨o,ho,no⟩ := natFacts F hn
  suffices ∀ k, W.r k o → ∃ p, Internal.Vec W k p ∧ ∀ i, W.r i k → Internal.Get W p i i from
    this n no
  refine setInduction F ?_ ?_
  · repeat' first | refine dGet F _ _ _ | refine dVec F _ _ | refine dparam _ _
                  | refine D.mem _ _ _ | apply D.all | apply D.imp | apply D.ex | apply D.and
  intro k ih hk
  rcases ((omegaOrder W.r F o ho).2 k hk).2.2.1 with e|⟨j,jo,jk⟩
  · have eq : k = W.num 0 := setExt F fun t => iff_of_false (e t) (W.zero t)
    exact ⟨W.num 0,deriveAtom (fun _ => .inl ⟨eq,rfl⟩),fun i hi => (e i hi).elim⟩
  obtain ⟨p,vp,gp⟩ := ih j ((jk j).mpr (.inr rfl)) jo
  obtain ⟨z,vz,gz,r⟩ := snoc F ⟨o,(UP.omegaReal _).mpr ho,jo⟩ jk vp j
  exact ⟨z,vz,fun i hi => ((jk i).mp hi).elim (fun h => r i h i (gp i h)) (fun h => h.symm ▸ gz)⟩

theorem initMap (hn : Internal.NatCode W n) (hl : Internal.NatCode W l) (nl : Internal.Succ W n l) :
    ∃ p, initialSlots W n l p := by
  obtain ⟨p,v,g⟩ := indices F hn
  refine ⟨p,⟨hn,hl,v,fun i hi => ⟨i,g i hi,(nl i).mpr (.inl hi)⟩,?_⟩,g⟩
  intro i j k hi hj a b
  exact (getUnique F (g i hi) a).trans (getUnique F b (g j hj))

theorem labels (hn : Internal.NatCode W n) : ∃ t, Internal.labels W n t := by
  obtain ⟨p,v,g⟩ := indices F hn
  let R := fun i y => y = W.pair (W.num 0) i
  have dr : Def₂ W.r R := by
    intro α i j
    exact (dpair F (0 : Fin 3) 1 2).sub ![.inr (W.num 0),.inl i,.inl j]
  obtain ⟨t,_,vt,r⟩ := argsBuild F dr hn v (fun i hi => ⟨i,_,g i hi,rfl⟩)
  refine ⟨t,vt,fun i hi => ?_⟩
  obtain ⟨u,y,gu,gy,ey⟩ := r i hi
  obtain rfl := getUnique F (g i hi) gu
  exact ey ▸ gy
end

section
variable (F : modelsZF W.r)
include F

theorem down {y} (v : inV W x a) (h : W.r y x) : inV W y a := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 a (ord v.1)).exists
  exact (inVIff F V hK _).mpr ((V.2.2.2.1 a K hK).1 x ((inVIff F V hK _).mp v) y h)

omit [Nonempty M] F in
theorem peel (v : inV W x a) : ∃ i, W.r i a ∧ ∀ y, W.r y x → inV W y i := by
  obtain ⟨o,b,g,hx,hg,tr,st,i,hi,ia⟩ := v
  refine ⟨i,ia,fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := (hg.1.1 y).mp (tr _ hx _ hy)
  exact ⟨(st _ _ hi).1,b,g,tr _ hx _ hy,hg,tr,st,z,hz,
    ((st _ _ hi).2 z).mpr ⟨y,z,hy,hz,.inr rfl⟩⟩

theorem buildV {i} (oa : IsOrdinal W.r a) (ia : W.r i a)
    (h : ∀ y, W.r y x → inV W y i) : inV W x a := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 a (ord oa)).exists
  have oi := ordMember (ord oa) ia
  obtain ⟨L,hL⟩ := (V.2.2.1 i oi).exists
  obtain ⟨z,hz⟩ := (V.1.1 x).exists
  have sub : setIncl W.r z i := by
    apply ((V.1.2 x z hz).2.2.2 i oi).mpr
    intro y hy t ht
    exact ((V.2.2.2.1 _ _ hL).2.2.2.2.2 _ _ ht).mp ((inVIff F V hL _).mp (h _ hy))
  apply (inVIff F V hK _).mpr
  apply ((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hz).mpr
  rcases (ordinalComparison W.r F z i (V.1.2 _ _ hz).1 oi).2.2.2.1.mp sub with lt|e
  · exact (ord oa).1 i ia z lt
  · rwa [e]

theorem ordLt (ox : IsOrdinal W.r x) (v : inV W x a) : W.r x a := by
  suffices ∀ t, isOrdSet W.r t → ∀ z, inV W t z → W.r t z from this x (ord ox) a v
  refine setInduction F ?_ ?_
  · repeat' first | refine D.ord _ _ | refine dInV F _ _ | refine D.mem _ _ _ | apply D.all | apply D.imp
  intro t ih ot z hz
  obtain ⟨i,iz,p⟩ := peel hz
  have sub : setIncl W.r t i := fun y hy => ih y hy (ordMember ot hy) i (p y hy)
  rcases (ordinalComparison W.r F t i ot (ordMember (ord hz.1) iz)).2.2.2.1.mp sub with lt|e
  · exact (ord hz.1).1 _ iz _ lt
  · rwa [e]

theorem pairBound {i y z} (v : inV W (W.pair i z) a)
    (low : ∀ l, inV W z l → inV W y l) : inV W (W.pair i y) a := by
  obtain ⟨s,hs,t,ht,h⟩ := W.pairs i z
  obtain ⟨p,hp,q,hq,g⟩ := W.pairs i y
  obtain ⟨l,la,vl⟩ := peel v
  have vt := vl t ((h t).mpr (.inr rfl))
  obtain ⟨j,jl,vj⟩ := peel vt
  have vi := vj i ((ht i).mpr (.inl rfl))
  have vy := low j (vj z ((ht z).mpr (.inr rfl)))
  refine buildV F v.1 la ?_
  intro w hw
  apply buildV F vt.1 jl
  intro u hu
  rcases (g w).mp hw with rfl|rfl
  · rcases (hp u).mp hu with rfl|rfl <;> assumption
  · rcases (hq u).mp hu with rfl|rfl <;> assumption

theorem entryBound {g u v i y} (sec : sectionMem W P l u v g)
    (sv : inV W P.S a) (hi : W.r i l) (gy : graphValue W.r g i y) :
    inV W (W.pair i y) a := by
  obtain ⟨_,_,q,_,p,hp,_,e⟩ := id sec
  obtain ⟨x,b,c,_,gb,⟨w,hw,k⟩,z⟩ := e i hi
  obtain rfl := vals sec.2.1.1 gy gb
  obtain rfl := (pairExists W.r F _ _).unique z (W.pairs x y)
  obtain rfl := (pairExists W.r F _ _).unique k (W.pairs i (W.pair x y))
  have pw := down F (down F sv hp) hw
  have right {u v l} (h : inV W (W.pair u v) l) : inV W v l := by
    obtain ⟨_,_,t,ht,hp⟩ := W.pairs u v
    exact down F (down F h ((hp t).mpr (.inr rfl))) ((ht v).mpr (.inr rfl))
  exact pairBound F pw (fun _ => right)
end

section
variable (F : modelsZF W.r)
include F

def rankAtom (W : World M) (u v : M) := W.pair (W.num 3) (W.pair u v)

omit F in
theorem rankHolds {S : Stage M} {u v} :
    Internal.holds W S (rankAtom W u v) ↔ inV W u v := by
  simp [Internal.holds,rankAtom,pairEq,numEq]

theorem trueAtom {S : Stage M} {R : M → M → Prop} {s c y}
    (d : Def₂ W.r R) (f : Functional R)
    (atc : Internal.atom W (Internal.term W true R s) c y) :
    Eval W R S η s c (W.num 1) ↔ Internal.holds W S y := by
  constructor
  · intro h
    by_contra bad
    have no : Eval W R S η s c (W.num 0) :=
      deriveAtom fun _ => .inl ⟨_,atc,.inr ⟨rfl,bad⟩⟩
    cases W.num_injective (evalUnique F d f c s _ _ h no)
  · exact fun h => deriveAtom fun _ => .inl ⟨_,atc,.inl ⟨rfl,h⟩⟩

def topBody (W : World M) (l : M) :=
  W.pair (W.num 6) (W.pair
    (rankAtom W (W.pair (W.num 1) (W.pair (W.num 0) l)) (W.num 0)) (W.num 0))

theorem bodyIff {S : Stage M} {δ y} (o : IsOrdinal W.r η) (ln : W.r l n)
    (ga : Internal.Get W x l a) :
    Eval W (Internal.value W n κ δ x) S η (W.pair y (W.num 0)) (topBody W l) (W.num 1) ↔
      ¬ inV W a y := by
  let R := Internal.value W n κ δ x
  let c := rankAtom W (W.pair (W.num 1) (W.pair (W.num 0) l)) (W.num 0)
  let s := W.pair y (W.num 0)
  have d : Def₂ W.r R := dValue F n κ δ x
  have f : Functional R := valueUnique F n κ δ x
  have atc : Internal.atom W (Internal.term W true R s) c (rankAtom W a y) := by
    refine .inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,?_,?_,rfl⟩)
    · exact (termSkip F).mpr (baseTerm (.inl ⟨_,ln,rfl,ga⟩))
    · exact (termHead F).mpr rfl
  have zero : Eval W R S η s (W.num 0) (W.num 0) := by
    refine deriveAtom fun _ => .inl ⟨_,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,?_⟩⟩
    simp [Internal.holds,zero_ne_pair]
  unfold topBody
  rw [evalEq F d f o,stepAtImp]
  constructor
  · rintro ⟨i,j,hi,hj,h⟩ v
    have eq := evalUnique F d f c s _ _ hi
      ((trueAtom F d f atc).mpr (rankHolds.mpr v))
    have ej := evalUnique F d f _ s _ _ hj zero
    rcases h with ⟨_,t⟩|⟨e,_⟩
    · cases W.num_injective (ej.symm.trans (t eq))
    · cases W.num_injective e
  · intro h
    have ec : Eval W R S η s c (W.num 0) :=
      deriveAtom fun _ => .inl ⟨_,atc,.inr ⟨rfl,fun t => h (rankHolds.mp t)⟩⟩
    exact ⟨_,_,ec,zero,.inl ⟨rfl,id⟩⟩

theorem largest (ln : W.r l n) (r : Internal.Realizes W H.val η P.δ n x κ b)
    (ga : Internal.Get W x l a) (oa : IsOrdinal W.r a) (da : W.r P.δ a)
    (ae : Internal.Succ W a η) :
    declares W P H l n κ b (fun t z _ => IsOrdinal W.r z ∧ Internal.Succ W z t) := by
  let slot := W.pair (W.num 0) l
  let delta := W.pair (W.num 1) (W.num 0)
  let R := Internal.free W n κ none none
  have vs : Internal.term W false R (W.num 0) slot slot :=
    baseTerm (.inl ⟨_,ln,rfl,_,rfl,rfl⟩)
  have vd : Internal.term W false R (W.num 0) delta delta :=
    baseTerm (.inr (.inl ⟨rfl,rfl⟩))
  have low : W.r (rankAtom W delta slot) b := by
    apply r.mem_iff.mpr
    constructor
    · unfold Internal.legal Internal.rename
      exact deriveAtom fun _ => .inl (.inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,vd,vs,rfl⟩))
    · unfold Internal.truth
      dsimp only
      refine deriveAtom fun _ => .inl ⟨rankAtom W P.δ a,?_,.inl ⟨rfl,rankHolds.mpr (ordinalInV F oa da)⟩⟩
      exact .inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,baseTerm (.inr (.inl ⟨rfl,rfl⟩)),
        baseTerm (.inl ⟨_,ln,rfl,ga⟩),rfl⟩)
  have top : W.r (W.pair (W.num 7) (topBody W l)) b := by
    apply r.mem_iff.mpr
    constructor
    · apply (renEq F (R := R)).mpr
      refine .inr (.inr ⟨_,_,rfl,rfl,(renEq F).mpr (.inr (.inl ⟨_,_,_,_,rfl,rfl,?_,?_⟩))⟩)
      · refine deriveAtom fun _ => .inl (.inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,?_,?_,rfl⟩))
        · exact termPush F (W.num 0) vs
        · exact deriveAtom fun _ => .inr ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩
      · exact deriveAtom fun _ => .inl (.inl ⟨rfl,rfl⟩)
    · have all (y) (hy : inV W y η) :
          Eval W (Internal.value W n κ P.δ x) (H.val η) η (W.pair y (W.num 0))
            (topBody W l) (W.num 1) := by
        apply (bodyIff F r.2.2.1.1 ln ga).mpr
        intro v
        have ay := ordLt F oa v
        rcases (ae y).mp (ordLt F v.1 hy) with ya|e
        · exact irreflSet F a ((ord oa).1 y ya a ay)
        · exact irreflSet F a (e ▸ ay)
      exact (evalEq F (dValue F _ _ _ _) (valueUnique F _ _ _ _) r.2.2.1.1).mpr
        (stepAtAll.mpr ⟨fun y hy => ⟨_,all y hy⟩,.inl ⟨rfl,all⟩⟩)
  intro t z rz y _ gy _
  have vy : inV W P.δ y := by
    apply (rankHolds (S := H.val t)).mp
    refine (trueAtom F (η := t) (s := W.num 0) (c := rankAtom W delta slot)
      (dValue F n κ P.δ z) (valueUnique F n κ P.δ z) ?_).mp (rz.mem_iff.mp low).2
    exact .inr (.inl ⟨_,_,_,_,_,.inr (.inr rfl),rfl,baseTerm (.inr (.inl ⟨rfl,rfl⟩)),
      baseTerm (.inl ⟨_,ln,rfl,gy⟩),rfl⟩)
  obtain ⟨w,gw,vw⟩ := rz.2.2.2.1.2.2 l ln
  obtain rfl := getUnique F gy gw
  have yt := ordLt F vy.1 vw
  have ht := (stepAtAll.mp (evalOut F (dValue F n κ P.δ z) (valueUnique F n κ P.δ z)
    (A := H.val t) (η := t) (s := W.num 0) (a := W.pair (W.num 7) (topBody W l))
    (i := W.num 1) (rz.mem_iff.mp top).2)).2
  rcases ht with ⟨_,all⟩|⟨e,_⟩
  · have ot := ord rz.2.2.1.1
    refine ⟨vy.1,fun i => ⟨fun hi => ?_,fun e => e.elim (ot.1 _ yt _) (fun e => e.symm ▸ yt)⟩⟩
    rcases ot.2.2.2.1 i hi y yt with e|e|e
    · exact .inr e
    · exact .inl e
    · have oi := (ordinalRealize W.r (fun _ => i) ()).2.1.mpr (ordMember ot hi)
      exact ((bodyIff F rz.2.2.1.1 ln gy).mp (all i (ordinalInV F rz.2.2.1.1 hi))
        (ordinalInV F oi e)).elim
  · cases W.num_injective e
end

theorem makeElastic (Z : SetTheory.models W.r Core.ZFC)
    (wd : Woodin.IsWoodin W.r P.δ) (oa : IsOrdinal W.r a) (da : W.r P.δ a)
    (ae : Internal.Succ W a η) (oe : IsOrdinal W.r η)
    (tu : Internal.Tuple W a n x) (bd : W.r κ P.δ) :
    ∃ τ b, W.r κ τ ∧ W.r τ P.δ ∧ Inacc W τ ∧
      Internal.Realizes W H.val η P.δ n x τ b ∧ Internal.Elastic W n b := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨τ,kt,td,it,mv⟩ := D01_09c3.movesAbove Z H.property wd oa da tu bd
  have av := (ae a).mpr (.inr rfl)
  have de := (ord oe).1 _ av _ da
  have kt' := (ord oe).1 _ de _ td
  have vt : Internal.Tuple W η n x := by
    refine ⟨tu.1,tu.2.1,fun i hi => ?_⟩
    obtain ⟨y,g,v⟩ := tu.2.2 i hi
    exact ⟨y,g,inVMono F oe av v⟩
  obtain ⟨b,r⟩ := types W Z H.val η P.δ n x τ oe (inaccDomain F it tu.1).1 kt'
    (ordinalInV F oe de) vt
  have hd := (H.property η oe).2 n P.δ τ x |>.mpr
    ⟨r.2.2.1,ordinalInV F oe kt',vt,(WoodinSize.size W.r Z _ wd).1,it,td,a,ae,ordinalInV F oa da,tu,mv⟩
  obtain ⟨t,lab⟩ := labels F tu.1
  refine ⟨τ,b,kt,td,it,r,tu.1,t,lab,r.mem_iff.mpr ⟨?_,?_⟩⟩
  · unfold Internal.legal Internal.rename
    refine deriveAtom fun _ => .inl (.inr (.inr (.inr ⟨_,_,_,_,_,_,_,tu.1,rfl,?_,?_,?_,rfl⟩)))
    · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
    · exact baseTerm (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    · exact ⟨lab.1,lab.1,fun i hi => ⟨_,_,lab.2 i hi,lab.2 i hi,
        baseTerm (.inl ⟨_,hi,rfl,_,rfl,rfl⟩)⟩⟩
  · unfold Internal.truth
    dsimp only
    refine deriveAtom fun _ => .inl ⟨W.pair (W.num 5) (W.pair n (W.pair P.δ (W.pair τ x))),
      ?_,.inl ⟨rfl,.inr (.inr ⟨_,rfl,hd⟩)⟩⟩
    refine .inr (.inr (.inr ⟨_,_,_,_,_,_,_,tu.1,rfl,?_,?_,?_,rfl⟩))
    · exact baseTerm (.inr (.inl ⟨rfl,rfl⟩))
    · exact baseTerm (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    · refine ⟨lab.1,tu.2.1,fun i hi => ?_⟩
      obtain ⟨y,g,_⟩ := tu.2.2 i hi
      exact ⟨_,_,lab.2 i hi,g,baseTerm (.inl ⟨_,hi,rfl,g⟩)⟩

theorem synchronize (h : assumptions W P A) (hs : Omega.finiteSeq W.r P.X k s)
    (ht : Omega.finiteSeq W.r P.ω k t) : ∃ q, sync W P k s t q := by
  have F := zf h
  let R (i y : M) := ∃ a b, graphValue W.r s i a ∧ graphValue W.r t i b ∧ y = W.pair a b
  have dr : D W.r (fun v : Bool → M => R (v true) (v false)) := by
    unfold R
    repeat' first | refine dgraph _ _ _ | refine dpair F _ _ _ | apply D.ex | apply D.and
  obtain ⟨n,p,v,hp⟩ := D.binary (R := R) dr
  obtain ⟨q,hq,e⟩ := (exactGraph W.r F p v k (by
    intro i hi
    obtain ⟨a,ga⟩ := (hs.1.1.1 i).mp hi
    obtain ⟨b,gb⟩ := (ht.1.1.1 i).mp hi
    refine ⟨_,(hp i _).mpr ⟨a,b,ga,gb,rfl⟩,fun z hz => ?_⟩
    obtain ⟨a',b',ga',gb',rfl⟩ := (hp i z).mp hz
    rw [vals hs.1 ga' ga,vals ht.1 gb' gb])).exists
  refine ⟨q,hs,ht,⟨hq,?_⟩,?_⟩
  · intro i y gy
    obtain ⟨a,b,ga,gb,rfl⟩ := (hp i y).mp ((e i y).mp gy).2
    exact (h.2.2.2.2.1 _).mpr ⟨a,b,hs.2 _ _ ga,ht.2 _ _ gb,rfl⟩
  · intro i hi
    obtain ⟨a,ga⟩ := (hs.1.1.1 i).mp hi
    obtain ⟨b,gb⟩ := (ht.1.1.1 i).mp hi
    exact ⟨_,_,ga,gb,(e i _).mpr ⟨hi,(hp i _).mpr ⟨_,_,ga,gb,rfl⟩⟩⟩

theorem succNat (h : assumptions W P A) (hk : W.r k P.ω) (kl : Internal.Succ W k l) : W.r l P.ω := by
  obtain ⟨l',hl',kl'⟩ := (omega h).1.2 k hk
  rwa [succEq (zf h) kl kl']

theorem natural (h : assumptions W P A) (hk : W.r k P.ω) : Internal.NatCode W k :=
  ⟨P.ω,(UP.omegaReal _).mpr (omega h),hk⟩

theorem dataTuple (h : assumptions W P A) (sec : sectionMem W P k s t f)
    (ds : dataSlots W P.S k f l d) (sv : inV W P.S a) : Internal.Tuple W a l d := by
  have F := zf h
  have kl := ds.2.2.1
  have hl := succNat h sec.1 kl
  have fac := omegaOrder W.r F _ (omega h)
  refine ⟨natural h hl,ds.2.2.2.1,fun i hi => ?_⟩
  rcases (fac.2 i (fac.1 l hl i hi)).2.2.1 with e|⟨j,hj,ji⟩
  · have eq : i = W.num 0 := setExt F fun t => iff_of_false (e t) (W.zero t)
    subst i
    exact ⟨_,ds.2.2.2.2.1,sv⟩
  have jk : W.r j k := by
    rcases (kl j).mp ((fac.2 l hl).1 _ hi j ((ji j).mpr (.inr rfl))) with lt|eq
    · exact lt
    subst j
    obtain rfl := succEq F ji kl
    exact (irreflSet F _ hi).elim
  obtain ⟨i',y,ji',gy,g⟩ := ds.2.2.2.2.2 j jk
  obtain rfl := succEq F ji ji'
  exact ⟨_,g,entryBound F sec sv jk gy⟩

theorem extendData {g u v} (h : assumptions W P A) (sec : sectionMem W P l u v g)
    (cut : Homogeneity.cut W.r g k f) (ds : dataSlots W P.S k f l d)
    (ln : Internal.Succ W l n) :
    ∃ z, dataSlots W P.S l g n z ∧
      ∀ i, W.r i l → ∀ y, Internal.Get W d i y → Internal.Get W z i y := by
  have F := zf h
  have kl := ds.2.2.1
  have fac := omegaOrder W.r F _ (omega h)
  have hk := fac.1 _ sec.1 k ((kl k).mpr (.inr rfl))
  obtain ⟨a,ga⟩ := (sec.2.1.1.1.1 k).mp ((kl k).mpr (.inr rfl))
  obtain ⟨z,vz,gz,r⟩ := snoc F (natural h sec.1) ln ds.2.2.2.1 (W.pair k a)
  obtain ⟨o,ho,eo⟩ := (omega h).1.1
  have eq : o = W.num 0 := setExt F fun i => iff_of_false (eo i) (W.zero i)
  subst o
  have zl : W.r (W.num 0) l := by
    rcases (fac.2 k hk).2.2.2.1 _ ho with e|e|e
    · exact (kl _).mpr (.inl e)
    · exact (kl _).mpr (.inr e)
    · exact (W.zero _ e).elim
  refine ⟨z,⟨natural h sec.1,sec.2.1.1,ln,vz,r _ zl _ ds.2.2.2.2.1,?_⟩,r⟩
  intro i hi
  rcases (kl i).mp hi with ik|rfl
  · obtain ⟨j,y,ij,gy,gj⟩ := ds.2.2.2.2.2 i ik
    obtain ⟨j',_,ij',gap⟩ := (fac.2 i (fac.1 k hk i ik)).2.2.2.2
    obtain rfl := succEq F ij ij'
    exact ⟨j,y,ij,gvSub cut.2 gy,r j ((kl j).mpr (((gap k hk).mp ik).symm)) _ gj⟩
  · exact ⟨l,a,kl,ga,gz⟩

theorem insertMap {m} (F : modelsZF W.r) (ln : Internal.Succ W l n)
    (nm : Internal.Succ W n m) (hl : Internal.NatCode W l) (hn : Internal.NatCode W n)
    (hm : Internal.NatCode W m) : ∃ p, insertBeforeLast W l n m p := by
  obtain ⟨p,vp,gp⟩ := indices F hl
  obtain ⟨z,vz,gz,r⟩ := snoc F hl ln vp n
  have first (i) (hi : W.r i l) := r i hi i (gp i hi)
  have ne (i) (hi : W.r i l) : i ≠ n :=
    fun e => irreflSet F n (e ▸ (ln i).mpr (.inl hi))
  refine ⟨z,⟨hn,hm,vz,?_,?_⟩,first,gz⟩
  · intro i hi
    rcases (ln i).mp hi with h|rfl
    · exact ⟨i,first i h,(nm i).mpr (.inl hi)⟩
    · exact ⟨_,gz,(nm n).mpr (.inr rfl)⟩
  · intro i j k hi hj gi gj
    rcases (ln i).mp hi with u|rfl <;> rcases (ln j).mp hj with v|rfl
    · exact (getUnique F (first i u) gi).trans (getUnique F gj (first j v))
    · exact (ne i u ((getUnique F (first i u) gi).trans (getUnique F gj gz))).elim
    · exact (ne j v ((getUnique F (first j v) gj).trans (getUnique F gi gz))).elim
    · rfl

theorem pointwise {u v g β m} (h : assumptions W P A)
    (adm : admissible W P n κ b) (kl : Internal.Succ W k l) (ln : Internal.Succ W l n)
    (nm : Internal.Succ W n m) (decl : declares W P H l n κ b (fun η a _ => twoBelow W η a))
    (bd : W.r β P.δ) (sec : sectionMem W P l u v g) (cut : Homogeneity.cut W.r g k f)
    (r : height W P H k s t κ b f η) :
    ∃ τ d c p, W.r β τ ∧ admissible W P m τ d ∧ flat W m τ d n c ∧ Internal.Elastic W n c ∧
      declares W P H n m τ d (fun ν a _ => IsOrdinal W.r a ∧ Internal.Succ W a ν) ∧
      insertBeforeLast W l n m p ∧ Internal.Exceeds W H P.δ n m p τ d κ b ∧
      ∃ ν, witness W P H l g τ d ν ∧ W.r ν η := by
  have F := zf h
  have Z := zfc h
  obtain ⟨l',n',d,q,x,a,ds,ln',iq,mt,ga,da,sv,rx⟩ := r.2.1
  obtain rfl := succEq F kl ds.2.2.1
  obtain rfl := succEq F ln ln'
  obtain ⟨oa,ν,ξ,av,vw,we⟩ := decl η x rx a P.S ga (atZero F kl ds iq mt)
  have ve := (vw ν).mpr (.inr rfl)
  have xe := (we ξ).mpr (.inr rfl)
  have ov := (ordinalRealize W.r (fun _ => ν) ()).2.1.mpr
    (ordMember (ordMember (witnessOrd r.2.1) xe) ve)
  obtain ⟨z,dz,pres⟩ := extendData h sec cut ds ln
  have tu := dataTuple h sec dz sv
  have od := h.1.1.1
  obtain ⟨t0,td,ma⟩ := maxOf od adm.2.2.2 bd
  obtain ⟨τ,c,tt,ut,it,rz,el⟩ := makeElastic (H := H) Z h.1 oa da av ov tu td
  have ot := ordMember od ut
  have kt := (maxBounds ma).1.elim (ot.1 _ tt _) (fun e => e.symm ▸ tt)
  have bt := (maxBounds ma).2.elim (ot.1 _ tt _) (fun e => e.symm ▸ tt)
  have hm := natural h (succNat h (succNat h sec.1 ln) nm)
  obtain ⟨y,vy,ya,save⟩ := snoc F tu.1 nm tu.2.1 a
  have an := (av a).mpr (.inr rfl)
  have ty : Internal.Tuple W ν m y := by
    refine ⟨hm,vy,fun i hi => ?_⟩
    rcases (nm i).mp hi with hi|rfl
    · obtain ⟨w,gw,v⟩ := tu.2.2 i hi
      exact ⟨w,save i hi w gw,inVMono F ov an v⟩
    · exact ⟨a,ya,ordinalInV F ov an⟩
  obtain ⟨d',ry⟩ := types W Z H.val ν P.δ m y τ ov rz.1 rz.2.1 rz.2.2.1 ty
  obtain ⟨j,ij⟩ := initMap F tu.1 hm nm
  have my : Internal.Match W n j z y := by
    intro i hi
    obtain ⟨w,gw,_⟩ := tu.2.2 i hi
    exact ⟨i,w,ij.2 i hi,gw,save i hi w gw⟩
  obtain ⟨c',ec',rc'⟩ := subtuple W Z _ _ _ _ _ _ _ _ _ _ ry ij.1 tu.2.1 my
  have ec : c = c' := setExt F fun i => Set.ext_iff.mp (rz.2.2.2.2.trans rc'.2.2.2.2.symm) i
  subst c'
  obtain ⟨p,ip⟩ := insertMap F ln nm iq.1.1 tu.1 hm
  refine ⟨τ,d',c,p,bt,⟨ry.record,it,ot.1 _ kt _ adm.2.2.1,ut⟩,⟨nm,j,ij,ec'⟩,el,
    largest F ((nm n).mpr (.inr rfl)) ry ya oa da av,ip,⟨kt,ip.1,η,ν,ξ,x,y,ve,xe,rx,ry,?_⟩,
    ν,⟨n,m,z,j,y,a,dz,nm,ij,my,ya,da,sv,ry⟩,(witnessOrd r.2.1).1 ξ xe ν ve⟩
  intro i hi
  rcases (ln i).mp hi with il|rfl
  · obtain ⟨u',w,gu,gw,gx⟩ := mt i il
    obtain rfl := getUnique F (iq.2 i il) gu
    exact ⟨i,w,ip.2.1 i il,gx,save i hi w (pres i il w gw)⟩
  · exact ⟨n,a,ip.2.2,ga,ya⟩

/-- A test indexed by the enumeration of Vδ. The old partial graph is G.
Only existence of a cheaper witness is needed on each fiber. -/
def cheaper (W : World M) (P : Data M) (H : {A // Hierarchy W A}) (e G k l m i g : M) :=
  ∃ τ d z w f η ν, z = W.pair m d ∧ w = W.pair τ z ∧ graphValue W.r e i w ∧
    Homogeneity.cut W.r g k f ∧ graphValue W.r G f η ∧ witness W P H l g τ d ν ∧ W.r ν η

theorem dCheaper (Z : SetTheory.models W.r Core.ZFC) (dh : Defined W H)
    (P : Data M) (e G k l m : M) : Def₂ W.r (cheaper W P H e G k l m) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have r : D W.r (fun s : Fin 4 → M => cheaper W P H e G (s 0) l (s 1) (s 2) (s 3)) := by
    unfold cheaper Homogeneity.cut setIncl
    repeat' first | refine dpair F _ _ _ | refine dgraph _ _ _ | refine dGraph _ _
                  | refine dW Z dh P l _ _ _ _ | refine D.mem _ _ _ | apply D.ex | apply D.all
                  | apply D.imp | apply D.and
  intro α i j
  exact r.sub ![.inr k,.inr m,.inl i,.inl j]

theorem first : Expected.first.{u} := by
  intro M _ W P H dh A h k s t κ b l n sup kl ln decl u v su tv cs ct β bd
  have F := zf h
  have Z := zfc h
  obtain ⟨l',n',kl',ln',adm⟩ := sup.1
  obtain rfl := succEq F kl kl'
  obtain rfl := succEq F ln ln'
  have hl := succNat h sup.2.1 kl
  have hn := succNat h hl ln
  obtain ⟨m,_,nm⟩ := (omega h).1.2 n hn
  obtain ⟨q,sq⟩ := synchronize h su tv
  obtain ⟨D,dD,gD⟩ := (filters h).1
  obtain ⟨U,mu⟩ := (gD.1.2 q ((dD q).mpr ⟨l,hl,sq.2.2.1⟩)).exists
  obtain ⟨⟨X,_,uf,comp⟩,⟨B,secB,hB⟩,_⟩ := (filters h).2 _ hl _ sq.2.2.1 _ mu
  have sec (g) (hg : W.r g B) : sectionMem W P l u v g :=
    ⟨hl,((secB g).mp hg).1,q,sq,((secB g).mp hg).2⟩
  obtain ⟨C,hC,old⟩ := pull h hl sq mu (.inr ((kl k).mpr (.inr rfl))) cs ct sup.2
  obtain ⟨G,_,_,hg⟩ := (graphs W P H dh A h k s t κ b).1
  have idel := (WoodinSize.size W.r Z _ h.1).1
  obtain ⟨e,en⟩ := enumerate Z idel
  have param := h.2.2.2.2.2.2.2.1.1
  have init : isInitial W.r P.δPlus :=
    (realInitial () (fun _ => P.δPlus)).mp param.2.2.2.2.2.2.1
  obtain ⟨L,hL,eq⟩ := sameTests Z init h.2.2.2.2.2.1 uf comp
    (R := cheaper W P H e G k l m) (dCheaper Z dh P e G k l m)
  obtain ⟨J,hJ,j⟩ := uf.1.1.2.2.2 B L hB hL
  obtain ⟨K,hK,r⟩ := uf.1.1.2.2.2 J C hJ hC
  obtain ⟨g,gK⟩ := uf.1.2 _ hK
  obtain ⟨gJ,gC⟩ := (r g).mp gK
  obtain ⟨gB,gL⟩ := (j g).mp gJ
  obtain ⟨f,cf,_,η,ht⟩ := old g gC
  obtain ⟨τ,d,c,p,bt,ad,fl,el,top,ip,exc,ν,wi,lt⟩ :=
    pointwise h adm kl ln nm decl bd (sec g gB) cf ht
  have packV := (ranks W Z m τ d ad.1).2 _ (inaccDomain F idel ad.1.1).1 ad.2.2.2
  obtain ⟨i,gi⟩ := (en.2.1 _).mp packV
  have ii := (en.1.1.1 i).mpr ⟨_,gi⟩
  have cheap : cheaper W P H e G k l m i g :=
    ⟨τ,d,_,_,f,η,ν,rfl,rfl,gi,cf,(hg _ _).mpr ht,wi,lt⟩
  have step (y) (hy : W.r y J) : sectionMem W P l u v y ∧
      ∃ f ν η, Homogeneity.cut W.r y k f ∧ height W P H l u v τ d y ν ∧
        height W P H k s t κ b f η ∧ W.r ν η := by
    obtain ⟨yb,yl⟩ := (j y).mp hy
    have sy := sec y yb
    obtain ⟨τ',d',z,w,x,μ,ξ,rfl,rfl,gv,cut,val,wit,lt'⟩ := (eq i ii g y gL yl).mp cheap
    obtain ⟨rfl,e'⟩ := W.pair_injective (vals en.1 gi gv)
    obtain ⟨_,rfl⟩ := W.pair_injective e'
    have hx := (hg _ _).mp val
    obtain ⟨ζ,hζ,le⟩ := minimal h dh sy wit
    exact ⟨sy,x,ζ,μ,cut,hζ,hx,le.elim (fun v => (witnessOrd hx.2.1).1 _ lt' _ v)
      (fun e => e.symm ▸ lt')⟩
  refine ⟨τ,d,m,c,p,bt,nm,⟨⟨⟨n,m,ln,nm,ad⟩,hl,q,U,J,sq,mu,hJ,?_⟩,sup,
    .inr ((kl k).mpr (.inr rfl)),cs,ct,hl,q,U,J,sq,mu,hJ,step⟩,fl,el,top,ip,exc⟩
  intro y hy
  obtain ⟨sy,_,ζ,_,_,hz,_⟩ := step y hy
  exact ⟨sy,ζ,hz⟩

end PC2D1.FND06.D01_09e1
