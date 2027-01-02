import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree

set_option Elab.async false
set_option maxHeartbeats 1000000
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.D01_09e2
open PreExtender TypeRecords LiftData D01_09e1 D01_09c2 ResponseTree Homogeneity
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {H : {C // Hierarchy W C}} {A T L L₁ R Γ x y z k i f η ν V q : M}

def reading (W : World M) (P : Data M) (H : {C // Hierarchy W C})
    (T y z k f η : M) : Prop :=
  ∃ t i n κ b s, cut W.r y k t ∧ graphValue W.r T i t ∧
    graphValue W.r z i (Internal.pack W n κ b) ∧ height W P H k s t κ b f η

def good (W : World M) (P : Data M) (H : {C // Hierarchy W C})
    (T y z k f : M) : Prop :=
  ∃ η, reading W P H T y z k f η ∧
    (k = W.num 0 ∨ ∃ j g ν, Internal.Succ W j k ∧ cut W.r f j g ∧
      reading W P H T y z j g ν ∧ W.r η ν)

theorem uniqueReading (h : assumptions W P A) (lt : listing W P T)
    (sy : Omega.finiteSeq W.r P.ω P.ω y) (gz : graphOn W.r z P.ω)
    (a : reading W P H T y z k f η) (b : reading W P H T y z k f ν) : η = ν := by
  obtain ⟨t,i,n,κ,d,s,c,v,w,r⟩ := a
  obtain ⟨t',i',n',κ',d',s',c',v',w',r'⟩ := b
  have et := cutEq (zf h) sy.1 c c'
  subst t'
  obtain rfl := (lt.2.2.1 t ⟨k,r.1.1,c.1,fun _ _ g => sy.2 _ _ (gvSub c.2 g)⟩).unique v v'
  obtain ⟨e,p⟩ := W.pair_injective (vals gz w w')
  obtain ⟨_,e'⟩ := W.pair_injective p
  subst κ' d'
  exact heightUnique (zf h) r ⟨r.1,r'.2⟩

theorem prefixOf (F : modelsZF W.r) (g : graphOn W.r y i)
    (sub : setIncl W.r k i) : ∃ t, cut W.r y k t := by
  obtain ⟨t,r⟩ := (existsRestriction W.r F y k).exists
  have ex (j) (hj : W.r j k) : ∃! a, graphValue W.r t j a := by
    obtain ⟨a,ga,ua⟩ := g.1.2 _ (sub _ hj)
    exact ⟨a,(restrictionValue F r).mpr ⟨hj,ga⟩,fun b gb => ua b ((restrictionValue F r).mp gb).2⟩
  refine ⟨t,⟨⟨fun j => ⟨fun hj => (ex j hj).exists,?_⟩,ex⟩,fun a ha => ((r a).mp ha).2⟩,
    fun a ha => ((r a).mp ha).1⟩
  exact fun ⟨_,gv⟩ => ((restrictionValue F r).mp gv).1

theorem largeGood (h : assumptions W P A) (lt : listing W P T)
    (treeR : construction W P H T L L₁ R Γ)
    (sq : sync W P P.ω x y q)
    (br : ∀ i, W.r i P.ω → ∃ s t, cut W.r x i s ∧ cut W.r z i t ∧ node W.r R i s t)
    (hk : W.r k P.ω) :
    ∃ p U B, cut W.r q k p ∧ graphValue W.r P.μ p U ∧ W.r B U ∧
      ∀ f, W.r f B → good W P H T y z k f := by
  have F := zf h
  have sub := (omegaOrder W.r F _ (D01_09e1.omega h)).1 k hk
  obtain ⟨t,ct⟩ := prefixOf F sq.2.1.1 sub
  have st : Omega.finiteSeq W.r P.ω k t :=
    ⟨ct.1,fun _ _ g => sq.2.1.2 _ _ (gvSub ct.2 g)⟩
  obtain ⟨i,gt,_⟩ := lt.2.2.1 t ⟨k,hk,st⟩
  have hi := (lt.1.1.1 i).mpr ⟨_,gt⟩
  obtain ⟨j,hj,ij⟩ := (D01_09e1.omega h).1.2 i hi
  obtain ⟨a,b,ca,cb,u,ur,gu,nu⟩ := br j hj
  obtain ⟨_,_,tr,_,_,rule⟩ := treeR
  obtain ⟨m,hm,gm,rangeU⟩ := tr.1 u ur
  have em := graphDomain F gu gm
  subst m
  have ii := (ij i).mpr (.inr rfl)
  obtain ⟨v,cv⟩ := prefixOf F gu (k := i) (fun a ha => (ij a).mpr (.inl ha))
  obtain ⟨k',s,t',l,n,κ,d,r,gt',st',ss,inputs,_,req,_,_,step,drop,law⟩ :=
    rule v i (tr.2 u ur j gu i ii v cv) cv.1
  have et := vals lt.1 gt gt'
  subst t'
  have ek := graphDomain F st.1 st'.1
  subst k'
  have link (m) (hm : W.r m j) :
      ∃ a b, graphValue W.r x m a ∧ graphValue W.r z m b ∧ graphValue W.r u m (W.pair a b) := by
    obtain ⟨a,b,c,ga,gb,gc,pc⟩ := nu m hm
    obtain rfl := (pairExists W.r F _ _).unique pc (W.pairs a b)
    exact ⟨a,b,gvSub ca.2 ga,gvSub cb.2 gb,gc⟩
  have sx : setIncl W.r s x := by
    apply graphSub F ss.1
    intro m mk w gw
    obtain ⟨a,b,g,gs⟩ := inputs m mk
    obtain ⟨a',b',ga,_,gp⟩ := link m ((gu.1.1 m).mpr ⟨_,gvSub cv.2 g⟩)
    obtain rfl := (W.pair_injective (vals gu (gvSub cv.2 g) gp)).1
    rwa [vals ss.1 gw gs]
  obtain ⟨a',w,_,gw,gp⟩ := link i ii
  obtain ⟨_,τ,e,rfl,ans⟩ := (law j u a' w ij cv gu gp).mp ur
  have down := drop τ e ans
  by_cases ei : i = W.num 0
  · have ek := graphDomain F st.1 (show graphOn W.r t (W.num 0) by
      rw [vals lt.1 gt (show graphValue W.r T i (W.num 0) by rw [ei]; exact lt.2.1)]
      exact (emptySeq (W := W) P.ω).1)
    obtain ⟨_,p,U,B,sp,mu,hB,ok⟩ := down.1.2
    refine ⟨p,U,B,⟨sp.2.2.1.1,syncSub F sp sq sx ct.2 sub⟩,mu,hB,?_⟩
    intro f hf
    obtain ⟨η,rh⟩ := (ok f hf).2
    exact ⟨η,⟨t,i,n,τ,e,s,ct,gt,gw,rh⟩,.inl ek⟩
  obtain ⟨_,a₀,k₀,s₀,t₀,x₀,σ,d₀,p₀,ai,g₀,sk,ct₀,_,ga,low,_⟩ := step ei
  obtain ⟨_,_,_,gz,gg⟩ := link a₀ ((ij _).mpr (.inl ai))
  obtain ⟨_,rfl⟩ := W.pair_injective (vals gu (gvSub cv.2 ga) gg)
  have both := D01_09e1.transitive W P H A h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ down low
  obtain ⟨_,p,U,B,sp,mu,hB,ok⟩ := both.2.2.2.2.2
  refine ⟨p,U,B,⟨sp.2.2.1.1,syncSub F sp sq sx ct.2 sub⟩,mu,hB,?_⟩
  intro f hf
  obtain ⟨_,g,η,ν,cg,rh,old,lt'⟩ := ok f hf
  exact ⟨η,⟨t,i,n,τ,e,s,ct,gt,gw,rh⟩,.inr ⟨k₀,g,ν,sk,cg,
    ⟨t₀,a₀,l,σ,d₀,s₀,⟨ct₀.1,fun _ m => ct.2 _ (ct₀.2 _ m)⟩,g₀,gz,old⟩,lt'⟩⟩

section
variable {α : Type}

theorem fixedCut (y : M) (k t : α) :
    D W.r (fun s => cut W.r y (s k) (s t)) :=
  (dCut (W := W) (0 : Fin 3) 1 2).sub ![.inr y,.inl k,.inl t]

theorem fixedValue (z : M) (i : α) {a : (α → M) → M} (da : DefTerm W a) :
    D W.r (fun s => graphValue W.r z (s i) (a s)) := by
  have d : D W.r (fun s => ∃ x, x = a s ∧ graphValue W.r z (s i) x) := by
    apply D.ex
    exact (da some none).and (dgraph z (some i) none)
  exact d.cong fun _ => by simp

theorem dReading (h : assumptions W P A) (dh : Defined W H) (T y z : M) (k f η : α) :
    D W.r (fun s => reading W P H T y z (s k) (s f) (s η)) := by
  have F := zf h
  unfold reading Internal.pack
  repeat' first | refine fixedCut _ _ _ | refine dgraph _ _ _
                | refine dHeight (zfc h) dh P _ _ _ _ _ _ _
                | refine fixedValue _ _ ?_ | apply D.ex | apply D.and
                | refine tvar _ | apply tpair F

theorem dGood (h : assumptions W P A) (dh : Defined W H) (T y z : M) :
    Def₂ W.r (good W P H T y z) := by
  intro α k f
  unfold good
  repeat' first | refine dReading h dh _ _ _ _ _ _ | refine dSucc _ _
                | refine dCut _ _ _ | refine D.mem _ _ _ | apply D.ex | apply D.and
                | apply dor | refine teq _ (tconst _)
end

theorem simultaneousGood (h : assumptions W P A) (dh : Defined W H)
    (pr : projects W.r P.ω P.Y P.γ P.S q)
    (large : ∀ k, W.r k P.ω → ∃ p U B, cut W.r q k p ∧ graphValue W.r P.μ p U ∧
      W.r B U ∧ ∀ f, W.r f B → good W P H T y z k f) :
    ∃ w, graphOn W.r w P.ω ∧ ∀ k, W.r k P.ω →
      ∃ f, cut W.r w k f ∧ good W P H T y z k f := by
  have F := zf h
  have dg : Def₂ W.r (good W P H T y z) := dGood h dh T y z
  let family (k B : M) := ∀ f, W.r f B ↔ good W P H T y z k f
  have df : Def₂ W.r family := by
    intro α k B
    unfold family
    apply D.all
    exact diff (D.mem _ none (some B)) (dg (some k) none)
  have atLevel (k) (hk : W.r k P.ω) : ∃ B, family k B ∧
      ∃ p U, cut W.r q k p ∧ graphValue W.r P.μ p U ∧ W.r B U := by
    obtain ⟨p,U,C,cp,mu,mc,ok⟩ := large k hk
    have sp : Omega.finiteSeq W.r P.Y k p :=
      ⟨cp.1,fun _ _ g => pr.1.2 _ _ (gvSub cp.2 g)⟩
    obtain ⟨X,hX,uf,_⟩ := ((filters h).2 k hk p sp U mu).1
    obtain ⟨B,hB⟩ := TypeArchive.cutSet F X (P := good W P H T y z k)
      ((dg true false).sub (fun b => if b then .inr k else .inl ()))
    have fam : family k B := by
      intro f
      rw [hB]
      refine ⟨And.right,fun a => ⟨?_,a⟩⟩
      obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,rh⟩,_⟩ := a
      exact (hX f).mpr rh.1.2.1
    exact ⟨B,fam,p,U,cp,mu,uf.1.1.2.2.1 C B mc (fun f m => ((hB f).mp m).1)
      (fun f m => (fam f).mpr (ok f m))⟩
  obtain ⟨_,φ,v,e⟩ := D.binary (R := family) (df true false)
  obtain ⟨Z,gZ,hZ⟩ := (exactGraph W.r F φ v P.ω (by
    intro k hk
    obtain ⟨B,hB,_⟩ := atLevel k hk
    refine ⟨B,(e k B).mpr hB,fun C hc => setExt F fun f => ?_⟩
    exact ((e k C).mp hc f).trans (hB f).symm)).exists
  have sim := h.2.2.2.2.2.2.2.1.2.2 q pr
  obtain ⟨w,sw,hw⟩ := sim Z gZ (by
    intro k hk
    obtain ⟨B,hB,p,U,cp,mu,m⟩ := atLevel k hk
    exact ⟨p,U,B,cp,mu,(hZ k B).mpr ⟨hk,(e k B).mpr hB⟩,m⟩)
  refine ⟨w,sw.1,fun k hk => ?_⟩
  obtain ⟨B,f,g,cf,m⟩ := hw k hk
  exact ⟨f,cf,((e k B).mp ((hZ k B).mp g).2 f).mp m⟩

/-- Minimize over the internally definable heights on the common witness. -/
theorem noDescent (h : assumptions W P A) (dh : Defined W H) (lt : listing W P T)
    (sy : Omega.finiteSeq W.r P.ω P.ω y) (gz : graphOn W.r z P.ω)
    {w : M} (gw : graphOn W.r w P.ω)
    (allGood : ∀ k, W.r k P.ω → ∃ f, cut W.r w k f ∧ good W P H T y z k f) : False := by
  let occursAt (η : M) := ∃ k f, W.r k P.ω ∧ cut W.r w k f ∧ reading W P H T y z k f η
  have d : D W.r (fun s : Unit → M => occursAt (s ())) := by
    unfold occursAt
    repeat' first | refine dReading h dh _ _ _ _ _ _ | refine fixedCut _ _ _
                  | refine dparam _ _ | apply D.ex | apply D.and
  have ex : ∃ η, isOrdSet W.r η ∧ occursAt η := by
    obtain ⟨f,cf,η,r,_⟩ := allGood _ (zeroNat h)
    refine ⟨η,?_,_,f,zeroNat h,cf,r⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,rh⟩ := r
    exact witnessOrd rh.2.1
  obtain ⟨η,_,⟨k,f,hk,cf,r⟩,minH⟩ := (least (zf h) d ex).exists
  obtain ⟨j,hj,kj⟩ := (D01_09e1.omega h).1.2 k hk
  obtain ⟨g,cg,ν,rν,step⟩ := allGood j hj
  rcases step with e | ⟨i,f',η',ij,c',r',less⟩
  · subst j
    exact W.zero _ ((kj k).mpr (.inr rfl))
  have ei := uniquePred (zf h) kj ij
  subst i
  have ef := cutEq (zf h) gw cf ⟨c'.1,fun _ m => cg.2 _ (c'.2 _ m)⟩
    (v := f')
  subst f'
  have eq := uniqueReading h lt sy gz r r'
  subst η'
  exact minH ν less ⟨j,g,hj,cg,rν⟩

theorem sound : Expected.sound.{u} := by
  intro M _ W P A H T L L₁ R Γ h dh lt _ tr V _ x pr
  obtain ⟨sx,z,sz,br⟩ := pr
  refine ⟨sx,?_⟩
  intro y sy mem
  have pres : presents W P A := h.2.2.2.2.2.2.2.2.1
  obtain ⟨a,b,e,q,sq,pq⟩ := (pres _).mp mem
  obtain ⟨rfl,rfl⟩ := W.pair_injective e
  obtain ⟨w,gw,ok⟩ := simultaneousGood h dh pq (fun _ hk => largeGood h lt tr sq br hk)
  exact noDescent h dh lt sy sz.1 gw ok

end PC2D1.FND06.D01_09e2
