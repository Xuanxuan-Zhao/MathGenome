import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EnumConversions
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C02_01
open Enumeration Register FND04 PairData EnumConversions
open private waitFor from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EnumConversions
open private unpack_pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartBridge
noncomputable section

theorem conversions : Spec.conversions :=
  ⟨domainToTestProof, compileTestProof, searchTestProof, rangeToStreamProof,
    streamToDomainProof, stagesProof⟩

private theorem indexOf {f : ℕ → ℕ} (h : Computable f) : ∃ e, Computes e f := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ h.partrec
  exact ⟨e,fun x => congrFun he x⟩

private theorem compOf {e f} (h : Computes e f) : Computable f :=
  (C01_06.universal.comp (.const e) .id).of_eq h

private theorem rangeIndex : ∃ t : ℕ → ℕ, Computable t ∧
    ∀ e, W (t e) = {y | ∃ x, y ∈ phi e x} := by
  obtain ⟨a,ca,ha⟩ := rangeToStreamProof
  obtain ⟨b,cb,hb⟩ := streamToDomainProof
  refine ⟨_,cb.comp ca,fun e => ?_⟩
  obtain ⟨f,hf,_,eq⟩ := ha e
  exact (hb _ f hf).trans eq

theorem presentations : Spec.presentations := by
  intro A
  obtain ⟨a,ca,ha⟩ := domainToTestProof
  obtain ⟨c,cc,hc⟩ := compileTestProof
  obtain ⟨b,cb,hb⟩ := searchTestProof
  have pr : CE A ↔ ∃ r : PRScheme 2, (∀ x u, r.eval ![x,u] = 0 ∨ r.eval ![x,u] = 1) ∧
      {x | ∃ u, r.eval ![x,u] = 1} = A := by
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨r,_,_,hr,eq⟩ := ha e
      exact ⟨r,hr,eq.symm⟩
    · rintro ⟨r,_,rfl⟩
      exact ⟨_,(hb _ (fun x u => r.eval ![x,u]) (hc r)).2.1⟩
  have ran : CE A ↔ ∃ f : ℕ → Part ℕ, Partrec f ∧ {y | ∃ x, y ∈ f x} = A := by
    constructor
    · intro h
      obtain ⟨r,_,eq⟩ := pr.mp h
      exact ⟨_,C01_06.universal.comp (.const _) .id,
        (hb _ (fun x u => r.eval ![x,u]) (hc r)).2.2.trans eq⟩
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨e,rfl⟩ := C01_06.acceptable.1 _ hf
      obtain ⟨_,_,ht⟩ := rangeIndex
      exact ⟨_,ht e⟩
  refine ⟨?_,ran,?_,pr⟩
  · constructor
    · rintro ⟨e,rfl⟩
      exact ⟨phi e,C01_06.universal.comp (.const _) .id,fun _ => Iff.rfl⟩
    · rintro ⟨f,hf,h⟩
      obtain ⟨e,rfl⟩ := C01_06.acceptable.1 _ hf
      exact ⟨e,Set.ext h⟩
  · constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := ran.mp h
      obtain ⟨e,rfl⟩ := C01_06.acceptable.1 _ hf
      obtain ⟨_,_,ht⟩ := rangeToStreamProof
      obtain ⟨s,_,hs⟩ := ht e
      exact ⟨s,hs⟩
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨e,he⟩ := indexOf hf
      obtain ⟨_,_,ht⟩ := streamToDomainProof
      exact ⟨_,ht e f he⟩

private abbrev Query := (ℕ × ℕ) × ℕ

-- Each trial is total. The output can depend on the successful trial.
private theorem selectIndex {a g : Query → ℕ} (ha : Primrec a) (hg : Primrec g) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e x,
      ((phi (t e) x).Dom ↔ ∃ n, a ((e,x),n) = 1) ∧
      ∀ y, y ∈ phi (t e) x → ∃ n, a ((e,x),n) = 1 ∧ g ((e,x),n) = y := by
  let p := fun (z : ℕ × ℕ) (n : ℕ) =>
    if a (z,n) = 1 then some (g (z,n)) else none
  have hp : Computable₂ p :=
    (Primrec.ite (Primrec.eq.comp ha (.const 1)) (Primrec.option_some.comp hg) (.const none)).to_comp
  obtain ⟨t,ct,ht⟩ := uniformIndex (f := fun e x => Nat.rfindOpt (p (e,x))) (Partrec.rfindOpt hp)
  refine ⟨t,ct,fun e x => ?_⟩
  rw [ht,Nat.rfindOpt_dom]
  constructor
  · simp [p]
  · intro y hy
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hy
    exact ⟨n,by simpa [p] using hn⟩

private theorem searchPair (e x : ℕ) :
    (∃ n, BoundedRun.H e (pairT x (fstT n)) (sndT n) = 1) ↔ ∃ y, pairT x y ∈ W e := by
  simp only [memW]
  exact ⟨fun ⟨n,h⟩ => ⟨_,_,h⟩,fun ⟨y,s,h⟩ =>
    ⟨pairT y s,by rw [(Pair.projections _ _).1,(Pair.projections _ _).2]; exact h⟩⟩

theorem dovetail : Spec.dovetail := by
  have a : Primrec (fun q : Query =>
      BoundedRun.H q.1.1 (pairT q.1.2 (fstT q.2)) (sndT q.2)) :=
    BoundedRun.H_pr.comp (.pair (.comp .fst .fst) (.pair
      (Pair.pairT_pr.comp (.comp .snd .fst) (Pair.fstT_pr.comp .snd)) (Pair.sndT_pr.comp .snd)))
  obtain ⟨t,ct,ht⟩ := selectIndex a (Pair.fstT_pr.comp .snd)
  refine ⟨t,ct,fun e x => ⟨(ht e x).1.trans (searchPair e x),fun y hy => ?_⟩⟩
  obtain ⟨n,h,rfl⟩ := (ht e x).2 y hy
  exact (memW _ _).mpr ⟨_,h⟩

theorem totalRanges : Spec.totalRanges := by
  let a := fun e n => BoundedRun.H e (fstT n) (sndT n)
  have pa : Primrec₂ a := BoundedRun.H_pr.comp
    (.pair .fst (.pair (Pair.fstT_pr.comp .snd) (Pair.sndT_pr.comp .snd)))
  have mem (e n) (h : a e n = 1) : fstT n ∈ W e := (memW _ _).mpr ⟨_,h⟩
  have hit (e y) (h : y ∈ W e) : ∃ n, a e n = 1 ∧ fstT n = y := by
    obtain ⟨s,hs⟩ := (memW _ _).mp h
    exact ⟨pairT y s,by simp [a,(Pair.projections _ _).1,(Pair.projections _ _).2,hs]⟩
  have test : Primrec (fun q : Query => a q.1.1 q.2) :=
    pa.comp (.comp .fst .fst) .snd
  have out : Primrec (fun q : Query =>
      if a q.1.1 q.1.2 = 1 then fstT q.1.2 else fstT q.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.comp pa .fst) (.const 1))
      (Pair.fstT_pr.comp (.comp .snd .fst)) (Pair.fstT_pr.comp .snd)
  obtain ⟨t,ct,ht⟩ := selectIndex test out
  have total (e) (h : (W e).Nonempty) : ∃ f, Computes (t e) f ∧ Set.range f = W e := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨n,hn,_⟩ := hit e y hy
    have dom (x) := (ht e x).1.mpr ⟨n,hn⟩
    let f := fun x => (phi (t e) x).get (dom x)
    have hf (x) : f x ∈ phi (t e) x := Part.get_mem _
    have eq (x) (hx : a e x = 1) : f x = fstT x := by
      obtain ⟨k,_,hk⟩ := (ht e x).2 _ (hf x)
      simpa [hx] using hk.symm
    refine ⟨f,fun x => Part.eq_some_iff.mpr (hf x),Set.ext fun z => ⟨?_,?_⟩⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨k,hk,he⟩ := (ht e x).2 _ (hf x)
      rw [← he]
      split
      · exact mem _ _ (by assumption)
      · exact mem _ _ hk
    · intro hz
      obtain ⟨x,hx,he⟩ := hit e z hz
      exact ⟨x,(eq x hx).trans he⟩
  refine ⟨⟨t,ct,total⟩,fun A => ⟨?_,?_⟩⟩
  · rintro ⟨⟨e,rfl⟩,hne⟩
    obtain ⟨f,hf,he⟩ := total e hne
    exact ⟨f,compOf hf,he⟩
  · rintro ⟨f,hf,rfl⟩
    refine ⟨(presentations _).2.1.mpr ⟨_,hf.partrec,Set.ext fun y => ?_⟩,⟨f 0,0,rfl⟩⟩
    change (∃ x, y ∈ Part.some (f x)) ↔ ∃ x, f x = y
    simp [eq_comm]

theorem memGraph (f : ℕ → Part ℕ) (x y) : pairT x y ∈ graph f ↔ y ∈ f x := by
  simp [graph,(Pair.projections _ _).1,(Pair.projections _ _).2]

theorem graphs : Spec.graphs := by
  have hp : Partrec₂ (fun e x => (phi e x).map (pairT x)) :=
    C01_06.universal.map (g := fun (z : ℕ × ℕ) y => pairT z.2 y)
      (Pair.pairT_pr.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨a,ca,ha⟩ := uniformIndex hp
  obtain ⟨b,cb,hb⟩ := rangeIndex
  have forward (e) : W (b (a e)) = graph (phi e) := by
    rw [hb]
    ext u
    change (∃ x, u ∈ phi (a e) x) ↔ sndT u ∈ phi e (fstT u)
    simp only [ha,Part.mem_map_iff]
    constructor
    · rintro ⟨x,y,h,rfl⟩
      rwa [(Pair.projections _ _).1,(Pair.projections _ _).2]
    · exact fun h => ⟨_,_,h,(Pair.reconstruction u).1⟩
  obtain ⟨t,ct,ht⟩ := dovetail
  have back (e f) (h : W e = graph f) : phi (t e) = f := by
    funext x
    have sound (y) (hy : y ∈ phi (t e) x) : y ∈ f x :=
      (memGraph _ _ _).mp (h ▸ (ht e x).2 y hy)
    apply Part.ext
    intro y
    refine ⟨sound y,fun hy => ?_⟩
    have hd := (ht e x).1.mpr ⟨y,h.symm ▸ (memGraph _ _ _).mpr hy⟩
    have hz := Part.get_mem hd
    exact Part.mem_unique (sound _ hz) hy ▸ hz
  refine ⟨⟨_,cb.comp ca,forward⟩,⟨t,ct,back⟩,fun f => ⟨?_,?_⟩⟩
  · intro hf
    obtain ⟨e,rfl⟩ := C01_06.acceptable.1 _ hf
    exact ⟨_,forward e⟩
  · rintro ⟨e,h⟩
    rw [← back _ _ h]
    exact C01_06.universal.comp (.const _) .id

private theorem sideIndex (v : ℕ) : ∃ t : ℕ → ℕ, Computable t ∧ ∀ e b,
    Computes e b → ∀ x, x ∈ W (t e) ↔ b x = v := by
  obtain ⟨t,ct,ht⟩ := waitFor (a := fun x _ => x) Computable.fst (.const v)
  refine ⟨t,ct,fun e b h x => ?_⟩
  change (phi (t e) x).Dom ↔ _
  simp [Part.dom_iff_mem,ht e x (fun _ => b x) (fun _ => h x)]

theorem decisions : Spec.decisions := by
  let left := fun q : Query => BoundedRun.H (fstT q.1.1) q.1.2 q.2
  let right := fun q : Query => BoundedRun.H (sndT q.1.1) q.1.2 q.2
  have pl : Primrec left := BoundedRun.H_pr.comp
    (.pair (Pair.fstT_pr.comp (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd))
  have pr : Primrec right := BoundedRun.H_pr.comp
    (.pair (Pair.sndT_pr.comp (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd))
  have test := Primrec.eq.comp pl (.const 1)
  obtain ⟨t,ct,ht⟩ := selectIndex (Primrec.ite test (.const 1) pr)
    (Primrec.ite test (.const 1) (.const 0))
  have race (e d) (h : W d = (W e)ᶜ) :
      ∃ b, Computes (t (pairT e d)) b ∧ Characteristic (W e) b := by
    have spec (x) := ht (pairT e d) x
    simp only [left,right,(Pair.projections e d).1,(Pair.projections e d).2] at spec
    have dom (x) : (phi (t (pairT e d)) x).Dom := by
      apply (spec x).1.mpr
      by_cases hx : x ∈ W e
      · obtain ⟨s,hs⟩ := (memW _ _).mp hx
        exact ⟨s,by simp [hs]⟩
      · obtain ⟨s,hs⟩ := (memW d x).mp (by rw [h]; exact hx)
        exact ⟨s,by simp [hs]⟩
    refine ⟨fun x => (phi (t (pairT e d)) x).get (dom x),
      fun x => Part.eq_some_iff.mpr (Part.get_mem _),fun x => ?_⟩
    obtain ⟨s,hs,he⟩ := (spec x).2 _ (Part.get_mem (dom x))
    dsimp only
    rw [← he]
    split
    · have hx := (memW e x).mpr ⟨s,by assumption⟩
      exact ⟨fun _ => rfl, fun hn => (hn hx).elim⟩
    · rw [ite_eq_right (by assumption)] at hs
      have hx := (memW d x).mpr ⟨s,hs⟩
      rw [h] at hx
      exact ⟨fun hm => (hx hm).elim,fun _ => rfl⟩
  obtain ⟨u,cu,hu⟩ := sideIndex 1
  obtain ⟨v,cv,hv⟩ := sideIndex 0
  have sides (e b A) (hb : Computes e b) (ha : Characteristic A b) :
      W (u e) = A ∧ W (v e) = Aᶜ := by
    constructor <;> ext x
    · rw [hu _ _ hb]
      by_cases hx : x ∈ A
      · simp [hx,(ha x).1 hx]
      · simp [hx,(ha x).2 hx]
    · rw [hv _ _ hb,Set.mem_compl_iff]
      by_cases hx : x ∈ A
      · simp [hx,(ha x).1 hx]
      · simp [hx,(ha x).2 hx]
  refine ⟨⟨fun e d => t (pairT e d),ct.comp Pair.pairT_pr.to_comp,race⟩,
    ⟨u,v,cu,cv,sides⟩,fun A => ⟨?_,?_⟩⟩
  · rintro ⟨b,hb,ha⟩
    obtain ⟨e,he⟩ := indexOf hb
    exact ⟨⟨_,(sides _ _ _ he ha).1⟩,⟨_,(sides _ _ _ he ha).2⟩⟩
  · rintro ⟨⟨e,rfl⟩,⟨d,h⟩⟩
    obtain ⟨b,hb,ha⟩ := race e d h
    exact ⟨b,compOf hb,ha⟩

theorem operations : Spec.operations := by
  have pre : Partrec₂ (fun z x => (phi (fstT z) x).bind (phi (sndT z))) :=
    (C01_06.universal.comp (Pair.fstT_pr.to_comp.comp .fst) .snd).bind
      (g := fun (q : ℕ × ℕ) y => phi (sndT q.1) y)
      (C01_06.universal.comp (Pair.sndT_pr.to_comp.comp (Computable.fst.comp .fst)) .snd)
  have img : Partrec₂ (fun z x => (phi (sndT z) x).bind (fun _ => phi (fstT z) x)) :=
    (C01_06.universal.comp (Pair.sndT_pr.to_comp.comp .fst) .snd).bind
      (g := fun (q : ℕ × ℕ) _ => phi (fstT q.1) q.2)
      (C01_06.universal.comp (Pair.fstT_pr.to_comp.comp (Computable.fst.comp .fst))
        (Computable.snd.comp .fst))
  obtain ⟨a,ca,ha⟩ := uniformIndex pre
  obtain ⟨b,cb,hb⟩ := uniformIndex img
  obtain ⟨r,cr,hr⟩ := rangeIndex
  have pinv (d e f) (h : Computes d f) : W (a (pairT d e)) = f ⁻¹' W e := by
    ext x
    change (phi _ x).Dom ↔ (phi e (f x)).Dom
    rw [ha,(Pair.projections _ _).1,(Pair.projections _ _).2,h]
    simp [Part.dom_iff_mem,Part.mem_bind_iff]
  have direct (d e f) (h : Computes d f) : W (r (b (pairT d e))) = f '' W e := by
    rw [hr]
    ext y
    change (∃ x, y ∈ phi _ x) ↔ ∃ x, (phi e x).Dom ∧ f x = y
    apply exists_congr
    intro x
    rw [hb,(Pair.projections _ _).1,(Pair.projections _ _).2,h,Part.mem_bind_iff]
    simp [Part.dom_iff_mem,eq_comm]
  have proj {n m : ℕ} (p : Fin m → Fin n) : ∃ t : ℕ → ℕ, Computable t ∧
      ∀ e (R : (Fin n → ℕ) → Prop), W e = relationCode R →
        W (t e) = relationCode (fun y => ∃ x, R x ∧ x ∘ p = y) := by
    let f := fun u => tupleT (List.ofFn (PartialTree.unpackTuple n u ∘ p))
    have pf : Primrec f := Pair.primitive.2.2.2.2.2.1.comp
      (Primrec.list_ofFn (fun i => Primrec.fin_app.comp (unpack_pr n) (.const (p i))))
    obtain ⟨d,hd⟩ := indexOf pf.to_comp
    refine ⟨fun e => r (b (pairT d e)),cr.comp (cb.comp
      (Pair.pairT_pr.to_comp.comp (.const d) .id)),fun e R h => ?_⟩
    rw [direct d e _ hd,h]
    ext z
    constructor
    · rintro ⟨u,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x ∘ p,⟨x,hx,rfl⟩,by simp [f,PartialTree.unpack_ofFn]⟩
    · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,by simp [f,PartialTree.unpack_ofFn]⟩
  refine ⟨⟨fun d e => a (pairT d e),fun d e => r (b (pairT d e)),
    ca.comp Pair.pairT_pr.to_comp,cr.comp (cb.comp Pair.pairT_pr.to_comp),
    fun d e f h => ⟨pinv d e f h,direct d e f h⟩⟩,?_,@proj,?_⟩
  · rintro f hf _ ⟨e,rfl⟩
    obtain ⟨d,hd⟩ := indexOf hf
    exact ⟨_,pinv _ _ _ hd⟩
  · rintro n m p R ⟨e,h⟩
    obtain ⟨_,_,ht⟩ := proj p
    exact ⟨_,ht _ _ h⟩

end
end PC2D1.FND05.C02_01
