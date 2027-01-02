import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hulls
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mostowski

open FirstOrder FirstOrder.Language Cardinal
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Absolute Core.Omega Codes
open PC2D1.FND06.SetTheory PC2D1.FND06.Mostowski
universe u v
namespace PC2D1.FND06.Hulls

theorem fixes : Expected.fixes.{u} := Mostowski.fixes

theorem transfer : Expected.transfer.{u,v} := by
  intro M N _ _ E F j el P o z m e k p
  have h := el (hullFormula P) ![o,z,m,e,k,p]
  have eq : j ∘ ![o,z,m,e,k,p] = ![j o,j z,j m,j e,j k,j p] := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at h
  exact h

theorem meaning : Expected.meaning.{u} := by
  intro M _ E o I P R m e k p
  simp only [Coded,hullFormula,sat_ex,sat_inf,Hull.injectionSpec,subSpec,Option.elim]
  refine exists_congr fun a => exists_congr fun f => and_congr ?_ (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))
  · simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim]
    rfl
  · simp only [agrees,Core.ball,sat_all,sat_imp,sat_iff,seqSpec,memClause,Option.elim,
      satReal,TotalAgreement]
    change (∀ c, E c o → _) ↔ _
    rw [subAll (E := E) (o := o)]
    exact forall_congr' fun c => imp_congr (accepts_clause R false _ _ _ _ _ I.ops.zero c
      rfl rfl rfl rfl) Iff.rfl

theorem internalHull : Expected.internalHull.{u} := by
  intro M _ E Z o ho D P Lw R m e hm p pm
  have H : modelsZF E := fun σ h => Z σ (Set.mem_insert_of_mem _ h)
  have ac := Z _ (Set.mem_insert Core.choiceAx Core.ZF)
  have io := omegaInitial H ac ho
  obtain ⟨k,⟨card,ik⟩,_⟩ := cardinalExists E H ac p
  have ⟨pk,kp⟩ := sizeInjections H card.2.1
  by_cases le : incl E o k
  · obtain ⟨a,pa,ak,el⟩ := skolemHull E H ac o ho D P Lw R m e hm k ik le p pm pk
    have ap := injectionTrans H ak kp
    exact ⟨a,pa,el,injectionTrans H ap,fun _ =>
      cantorBernstein E H a p ap (inclusionInjection H pa)⟩
  have ko : incl E k o := by
    rcases (ordinalComparison E H o k io.1 ik.1).1 with h|h|h
    · exact (le (ik.1.1 o h)).elim
    · subst k
      exact fun _ => id
    · exact io.1.1 k h
  obtain ⟨a,pa,ao,el⟩ := skolemHull E H ac o ho D P Lw R m e hm o io
    (fun _ => id) p pm (injectionTrans H pk (inclusionInjection H ko))
  exact ⟨a,pa,el,fun _ => ao,fun op =>
    cantorBernstein E H a p (injectionTrans H ao op) (inclusionInjection H pa)⟩

private theorem truthInCut {M : Type u} [Nonempty M] {E : M → M → Prop}
    {S : Set M} [Nonempty S] {o : S} {D : Machine E o.val}
    {I : Machine (sub E S) o} {P : Programs}
    (d : Down E S) (C : Context D P) (A : Syntax E S P D I)
    (B : Evaluation E S P D I) (pair : Core.satisfies (sub E S) Core.pairingAx default)
    (pow : Powers E S o) (m e : S) (hm : StructureOK E false m.val e.val m.val)
    (c : Codes.Num (sub E S) o) (s : S) (hs : finiteSeq E m.val o.val s.val) :
    TrueAt (sub E S) P false m e m c.val s ↔
      TrueAt E P false m.val e.val m.val c.val.val s.val := by
  have t := B false m e m hm
  obtain ⟨r,hr⟩ := t.1.exists
  obtain ⟨u,hu,_⟩ := graphExists C false m.val e.val m.val
  rw [t.2.1 r hr,holdsIff d,trueSpec C hm hu]
  have hz : I.ops.zero.val.val = D.ops.zero.val := congrArg Subtype.val (zeroLift d C A)
  rw [hz]
  exact compareGraph d C A pair pow hr hu hs (liftNum E S c) _

/-- Local form for cuts with room for syntax and satisfaction tables.
No Replacement schema in the cut is required. -/
theorem rankHullOfEvaluation {M : Type u} [Nonempty M] {E : M → M → Prop}
    {S : Set M} [Nonempty S] {o : S} {D : Machine E o.val}
    {I : Machine (sub E S) o} {P : Programs}
    (ac : Core.satisfies E Core.choiceAx default) (d : Down E S)
    (C : Context D P) (A : Syntax E S P D I)
    (B : Evaluation E S P D I) (pair : Core.satisfies (sub E S) Core.pairingAx default)
    (pow : Powers E S o) :
  ∀ (m e k p : S), StructureOK E false m.val e.val m.val →
  isInitial E k.val → incl E o.val k.val → incl E p.val m.val → injectsInto E p.val k.val →
  (∀ x, incl E x m.val → x ∈ S) → (∀ x, incl E x e.val → x ∈ S) →
  (∀ g, (∀ z, E z g → ∃ x, E x m.val ∧ ∃ y, E y k.val ∧ kuratowski E x y z) → g ∈ S) →
  Coded (sub E S) P o I.ops.zero.val m e k p := by
  have H := C.H
  have tr := truthInCut d C A B pair pow
  intro m e k p hm hk ok pm pk cm ce cg
  obtain ⟨a,pa,⟨g,hg,ran,inj⟩,f,s,t,_⟩ :=
    skolemHull E H ac _ C.ho D P C.Lw C.R _ _ hm _ hk ok _ pm pk
  have am := s.2.2.1
  have fe : incl E f e.val := by
    intro z hz
    obtain ⟨x,hx,y,hy,hxy⟩ := s.1.2.1 z hz
    obtain ⟨w,hw,q⟩ := ((s.2.2.2 x hx).2 y hy).mp ⟨z,hz,hxy⟩
    rwa [(pairExists E H x y).unique hxy q]
  have gs : g ∈ S := by
    apply cg
    intro z hz
    obtain ⟨x,hx,y,q⟩ := hg.2 z hz
    exact ⟨x,am x hx,y,ran x y ⟨z,hz,q⟩,q⟩
  let a' : S := ⟨a,cm a am⟩
  let f' : S := ⟨f,ce f fe⟩
  let g' : S := ⟨g,gs⟩
  apply (meaning _ o I P A.2.1 m e k p).mpr
  refine ⟨a',f',(inclIff d p a').mpr pa,⟨g',(graphIff d g' a').mpr hg,?_,?_⟩,?_,?_⟩
  · exact fun x y v => ran _ _ ((valueIff d g' x y).mp v)
  · exact fun x y z v w => Subtype.ext (inj _ _ _ ((valueIff d g' x z).mp v)
      ((valueIff d g' y z).mp w))
  · refine ⟨structureDown d s.1,structureDown d hm,(inclIff d a' m).mpr am,
      fun x hx => ⟨by simp,fun y hy => ?_⟩⟩
    exact (valueIff d f' x y).trans (((s.2.2.2 x.val hx).2 y.val hy).trans
      (valueIff d e x y).symm)
  · intro c hc v hv
    have hc' := (A.2.2.2.2.1 false _ _).mp hc
    rw [zeroLift d C A] at hc'
    have hv' := (finiteIff d a' o v).mp hv
    exact (tr a' f' s.1 c v hv').trans (((finiteAgreement C s).mpr t _ hc' _ hv').trans
      (tr m e hm c v (Hull.liftSeq am hv')).symm)

theorem rankHull : Expected.rankHull.{u} := by
  classical
  obtain ⟨P,T,ht,h⟩ := hierarchyAbsoluteness.{u}
  refine ⟨P,insert Core.pairingAx T,?_,?_⟩
  · intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl|t
    · simp [Core.ZF]
    · exact ht t
  intro M _ E Z S _ d hs
  have H : modelsZF E := fun σ h => Z σ (Set.mem_insert_of_mem _ h)
  have ac := Z _ (Set.mem_insert Core.choiceAx Core.ZF)
  obtain ⟨o,hi,ho,pow,⟨D,l,r,_,I,A,B⟩,_⟩ :=
    (h E H).2 S d (fun σ hσ => hs σ (Finset.mem_insert_of_mem hσ))
  have C : Context D P := ⟨H,ho,l,r⟩
  exact ⟨o,hi,ho,I,A.1,A.2.1,
    rankHullOfEvaluation ac d C A B (hs _ (Finset.mem_insert_self _ _)) pow⟩

open FirstOrder.Language.Substructure

theorem rounds : Expected.rounds.{u} := by
  intro K M _ _ count s
  let J := K.sum K.skolem₁
  let C := closure J s
  have base : s ⊆ C := subset_closure
  have bound : #C ≤ max ℵ₀ #s := by
    have h := lift_card_closure_le (L := J) (s := s)
    have hf : #(Σ i, J.Functions i) ≤ ℵ₀ :=
      card_functions_sum_skolem₁_le.trans (max_le le_rfl count)
    simp only [lift_uzero] at h
    refine h.trans (max_le (le_max_left _ _) ?_)
    have hh : Cardinal.lift.{u} #(Σ i, J.Functions i) ≤ ℵ₀ := lift_le_aleph0.mpr hf
    calc
      _ ≤ max ℵ₀ #s + max ℵ₀ #s := add_le_add (le_max_right _ _) (hh.trans (le_max_left _ _))
      _ = _ := by rw [add_eq_max (le_max_left _ _),max_self]
  refine ⟨C.elementarySkolem₁Reduct,?_,base,bound,fun inf =>
    le_antisymm (bound.trans (max_le inf le_rfl)) (mk_le_mk_of_subset base)⟩
  let U := fun n : ℕ => (step K)^[n] s
  have succ (n : ℕ) : U n.succ = step K (U n) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone U := monotone_nat_of_le_succ fun n => by
    rw [succ]
    exact Set.subset_union_left
  change (C : Set M) = ⋃ n, U n
  apply Set.Subset.antisymm
  · intro x hx
    apply Set.mem_iUnion.mpr
    refine closure_induction (L := J) (s := s) (p := fun z => ∃ n, z ∈ U n) hx
      (fun z hz => ⟨0,hz⟩) ?_
    intro n f t ht
    change ∀ i, ∃ k, t i ∈ U k at ht
    obtain ⟨k,hk⟩ := mono.directed_le.finite_le (fun i => Classical.choose (ht i))
    refine ⟨k+1,?_⟩
    rw [succ]
    exact Or.inr ⟨n,f,t,fun i => hk i (Classical.choose_spec (ht i)),rfl⟩
  · apply Set.iUnion_subset
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [succ]
      rintro x (h|⟨j,f,t,ht,rfl⟩)
      · exact ih h
      exact C.fun_mem f t (fun i => ih (ht i))

theorem membershipHull : Expected.membershipHull.{u} := by
  intro M _ E s
  let _ := Core.interpret E
  have cnt : L.card ≤ ℵ₀ := by
    apply mk_le_aleph0
  obtain ⟨H,_,hs,b,t⟩ := rounds L M cnt s
  refine ⟨H,inferInstanceAs (Nonempty H),hs,b,t,?_⟩
  intro n p v
  have h := (H.subtype.map_formula p v).symm
  have he : H.inducedStructure = Core.interpret (sub E (H : Set M)) := by
    unfold ElementarySubstructure.inducedStructure Substructure.inducedStructure Core.interpret
    congr 1
    funext n g
    cases g
  unfold Core.satisfies
  rw [← he]
  exact h

theorem collapse : Expected.collapse.{u,v} := by
  intro A M _ _ r E j el wf ext
  obtain ⟨B,c,iso,im,_⟩ := Mostowski.externalCollapse r wf ext
  let T := {z // z ∈ B}
  let f : A → T := fun x => ⟨c x,(iso.2.1 _).mpr ⟨x,rfl⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => iso.2.2.1 (congrArg Subtype.val e),?_⟩
    intro z
    obtain ⟨x,hx⟩ := (iso.2.1 _).mp z.property
    exact ⟨x,Subtype.ext hx⟩
  let i := (Equiv.ofBijective f bij).symm
  have inv (z : T) : c (i z) = z.val := congrArg Subtype.val (i.symm_apply_apply z)
  let _ : Nonempty T := Nonempty.map f inferInstance
  refine ⟨B,c,iso,im,i,inferInstanceAs (Nonempty T),inv,?_⟩
  let _ := Core.interpret r
  let _ := Core.interpret (fun x y : T => x.val ∈ y.val)
  have rel (x y : T) : r (i x) (i y) ↔ x.val ∈ y.val := by
    rw [iso.2.2.2,inv,inv]
  let e : T ≃[L] A := ⟨i,(by intro n g; cases g),(by intro n g x; exact rel _ _)⟩
  intro n p v
  exact (e.toElementaryEmbedding.map_formula p v).symm.trans (el p (i ∘ v))

theorem fixesImage : Expected.fixesImage.{u} := by
  intro A r wf j c rel im T subT tr x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    apply ZFSet.ext
    intro b
    rw [im]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' := (rel y x).mp hy
      rwa [ih y hy (tr _ hx _ hy')]
    · intro hb
      obtain ⟨y,rfl⟩ := subT (tr _ hx _ hb)
      have hy := (rel y x).mpr hb
      exact ⟨y,hy,ih y hy (tr _ hx _ hb)⟩

theorem inherited : Expected.inherited.{u} := by
  intro M _ E wf ext H _ el
  refine ⟨InvImage.wf Subtype.val wf, (extensionalitySemantics (sub E H)).mp ?_⟩
  let _ := Core.interpret E
  let _ := Core.interpret (sub E H)
  have h := el (Formula.relabel (Empty.elim : Empty → Fin 0) Core.extensionalityAx) default
  unfold Core.satisfies at h
  simp only [Formula.realize_relabel] at h
  have a := (extensionalitySemantics E).mpr ext
  unfold JointFoundations.FND02.satisfies Core.satisfies at *
  simpa only [Subsingleton.elim (default ∘ (Empty.elim : Empty → Fin 0) : Empty → H) default,
    Subsingleton.elim ((Subtype.val ∘ (default : Fin 0 → H)) ∘ Empty.elim : Empty → M) default]
    using h.mpr (by simpa only [Subsingleton.elim ((Subtype.val ∘ (default : Fin 0 → H)) ∘
      Empty.elim : Empty → M) default] using a)

end PC2D1.FND06.Hulls
