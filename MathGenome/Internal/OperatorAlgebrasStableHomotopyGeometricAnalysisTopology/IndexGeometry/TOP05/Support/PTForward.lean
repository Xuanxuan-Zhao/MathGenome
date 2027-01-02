import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTForward
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTransitions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_1

noncomputable section
open Set Filter Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.PTForward
open BordismSpec Result41Spec StructuredZeroSpec Result44Spec
open NormalTransport NormalTransport.Stages
open Result44 Result44.NormalMap Result44.TubePath StructuredZeroCore
open JointGeometry.UniversalBundle
variable {G : StructureGroup} {n r q d l : ℕ} {X : TopCat.{0}} {K L : Labels}

/-- Restrict a map which is an open embedding on an open chart. -/
lemma restrict_open {U W Z : Type} [TopologicalSpace U] [TopologicalSpace W]
    [TopologicalSpace Z] {a : U → W} {b : U → W} {f : W → Z}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (h : IsOpenEmbedding (f ∘ a)) (sub : range b ⊆ range a) :
    IsOpenEmbedding (f ∘ b) := by
  have eq (x : U) : Filter.map (f ∘ b) (𝓝 x) = 𝓝 (f (b x)) := by
    rw [← map_map,hb.map_nhds_eq]
    obtain ⟨y,hy⟩ := sub (mem_range_self x)
    rw [← hy,← ha.map_nhds_eq,map_map,h.map_nhds_eq]; rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (eq x).le) ?_
    (IsOpenMap.of_nhds_le fun x => (eq x).ge)
  intro x y he
  obtain ⟨u,hu⟩ := sub (mem_range_self x)
  obtain ⟨v,hv⟩ := sub (mem_range_self y)
  apply hb.injective
  change f (b x) = f (b y) at he
  rw [← hu,← hv] at he ⊢
  exact congrArg a (h.injective he)


open IsotopyLift (first)
variable (A : Cycle G n X) (h : CanAdd G l)

def splitN : Normal (growCycle A h) ≃ₜ Normal A × V l where
  toFun p := (⟨(p.val.1,first A.d l p.val.2),p.property⟩,lastPart A.d l p.val.2)
  invFun z := ⟨(z.1.val.1,Fin.append z.1.val.2 z.2),
    (IsotopyLift.join (A.data z.1.val.1).normal l (⟨_,z.1.property⟩,z.2)).property⟩
  left_inv p := Subtype.ext (Prod.ext rfl
    ((Fin.appendHomeomorph A.d l).apply_symm_apply p.val.2))
  right_inv z := by
    have e := (Fin.appendHomeomorph A.d l).symm_apply_apply (z.1.val.2,z.2)
    exact Prod.ext (Subtype.ext (Prod.ext rfl (congrArg Prod.fst e))) (congrArg (@Prod.snd (V A.d) (V l)) e)
  continuous_toFun := by
    have e := (Fin.appendHomeomorph A.d l).symm.continuous.comp
      (continuous_snd.comp (continuous_subtype_val (p := fun p : A.M × V (A.d+l) =>
        p.2 ∈ ((growCycle A h).data p.1).normal)))
    exact (((continuous_fst.comp continuous_subtype_val).prodMk e.fst).subtype_mk _).prodMk e.snd
  continuous_invFun := by
    have e := continuous_subtype_val.comp (continuous_fst (X := Normal A) (Y := V l))
    exact (e.fst.prodMk ((Fin.appendHomeomorph A.d l).continuous.comp
      (e.snd.prodMk continuous_snd))).subtype_mk _

def partialShrink (c : ℝ) (p : Normal (growCycle A h)) :=
  (splitN A h).symm (shrink c (splitN A h p).1,(splitN A h p).2)

lemma partial_family (u : C(I,ℝ)) (hu : ∀ i, 0 ≤ u i) :
    IsOpenEmbedding (fun z : I × Normal (growCycle A h) =>
      (z.1,partialShrink A h (u z.1) z.2)) := by
  let E := ((Homeomorph.refl I).prodCongr (splitN A h)).trans
    (Homeomorph.prodAssoc I (Normal A) (V l)).symm
  exact E.symm.isOpenEmbedding.comp (((shrink_family A u hu).prodMap
    (Homeomorph.refl (V l)).isOpenEmbedding).comp E.isOpenEmbedding)

def prodTube (c : ℝ) (p : Normal (growCycle A h)) :=
  Fin.append (tube A c (splitN A h p).1) (splitN A h p).2

lemma prod_eq (c : ℝ) :
    offset (growCycle A h) ∘ partialShrink A h c = prodTube A h c := by
  funext p
  let z := splitN A h p
  exact ((FramedCollapse.join A.d l).map_add (A.emb z.1.val.1,0)
    ((shrink c z.1).val.2,z.2)).symm.trans
    (congrArg (fun y => Fin.append (tube A c z.1) y) (zero_add z.2))

lemma prod_open {c : ℝ} (ho : IsOpenEmbedding (tube A c)) :
    IsOpenEmbedding (prodTube A h c) :=
  (Fin.appendHomeomorph A.d l).isOpenEmbedding.comp
    ((ho.prodMap (Homeomorph.refl (V l)).isOpenEmbedding).comp (splitN A h).isOpenEmbedding)

lemma partial_open {c : ℝ} (hc : 0 < c) : IsOpenEmbedding (partialShrink A h c) :=
  (splitN A h).symm.isOpenEmbedding.comp
    (((shrink_open A hc).prodMap (Homeomorph.refl (V l)).isOpenEmbedding).comp
      (splitN A h).isOpenEmbedding)

lemma range_partial (c : ℝ) (p : Normal (growCycle A h))
    (hp : 0 < denom (-c) (splitN A h p).1) : p ∈ range (partialShrink A h c) := by
  refine ⟨partialShrink A h (-c) p,?_⟩
  unfold partialShrink
  rw [Homeomorph.apply_symm_apply,show shrink c (shrink (-c) (splitN A h p).1) =
    (splitN A h p).1 by simpa only [neg_neg] using shrink_cancel hp]
  exact Homeomorph.symm_apply_apply _ _

lemma stays {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (p : Normal (growCycle A h)) :
    shrink t (partialShrink A h c p) ∈ range (partialShrink A h c) := by
  let z := partialShrink A h c p
  have h0 : 0 < denom (-c) (splitN A h z).1 := by
    unfold z partialShrink
    rw [Homeomorph.apply_symm_apply]
    exact (denom_cancel (denom_pos hc _)).symm ▸ inv_pos.mpr (denom_pos hc _)
  apply range_partial
  have e : (splitN A h (shrink t z)).1.val.2 =
      (Real.sqrt (denom t z))⁻¹ • (splitN A h z).1.val.2 := rfl
  change 0 < 1 + -c * squaredLength (splitN A h (shrink t z)).1.val.2
  rw [e,squaredLength_smul,inv_pow,Real.sq_sqrt (pos ht z).le]
  have h1 : 1 ≤ denom t z := le_add_of_nonneg_right (mul_nonneg ht (squaredLength_nonneg _))
  exact lt_of_lt_of_le h0 (add_le_add_right
    (mul_le_mul_of_nonpos_left (mul_le_of_le_one_left (squaredLength_nonneg _)
      (inv_le_one_of_one_le₀ h1)) (neg_nonpos.mpr hc.le)) _)

lemma mixed_open {c : ℝ} (hc : 0 < c) (ho : IsOpenEmbedding (tube A c))
    (u : C(I,ℝ)) (hu : ∀ i, 0 ≤ u i) :
    IsOpenEmbedding (fun z : I × Normal (growCycle A h) =>
      (z.1,tube (growCycle A h) (u z.1) (partialShrink A h c z.2))) := by
  let a := Prod.map (id : I → I) (partialShrink A h c)
  have ha : IsOpenEmbedding a := IsOpenEmbedding.id.prodMap (partial_open A h hc)
  apply restrict_open (f := Prod.map id (offset (growCycle A h))) ha
    ((shrink_family _ u hu).comp ha)
  · have e : Prod.map (id : I → I) (offset (growCycle A h)) ∘ a =
        Prod.map id (prodTube A h c) :=
      funext fun z => Prod.ext rfl (congrFun (prod_eq A h c) z.2)
    rw [e]
    exact IsOpenEmbedding.id.prodMap (prod_open A h ho)
  · rintro _ ⟨z,rfl⟩
    obtain ⟨p,hp⟩ := stays A h hc (hu z.1) z.2
    exact ⟨(z.1,p),Prod.ext rfl hp⟩

open CollapseSpec (collapse family)
open FramedCollapseSpec (S)

lemma move_tube {Z : Type} [TopologicalSpace Z] (F : C(OnePoint (Normal A),Z))
    (a : I → Normal A → V A.d)
    (ha : IsOpenEmbedding (fun z : I × Normal A => (z.1,a z.1 z.2)))
    {f g : C(S A.d,Z)}
    (ef : ∀ x, F (collapse (a 0) x) = f x)
    (eg : ∀ x, F (collapse (a 1) x) = g x) : f.HomotopicRel g {∞} := by
  refine ⟨{ toFun := F ∘ family a
            continuous_toFun := F.continuous.comp (Collapse.familyContinuous a ha)
            map_zero_left := ef
            map_one_left := eg
            prop' := ?_ }⟩
  rintro t _ rfl
  exact ef ∞

lemma zero_shrink (p : Normal A) : shrink 0 p = p := by
  apply Subtype.ext
  simp [shrink,denom]

lemma round_path {Z : Type} [TopologicalSpace Z]
    (F : C(OnePoint (Normal (growCycle A h)),Z))
    {c b : ℝ} (hc : 0 < c) (ho : IsOpenEmbedding (tube A c))
    (hb : 0 < b) (he : IsOpenEmbedding (tube (growCycle A h) b))
    {f g : C(S (A.d+l),Z)}
    (ef : ∀ x, F (collapse (prodTube A h c) x) = f x)
    (eg : ∀ x, F (collapse (tube (growCycle A h) b) x) = g x) :
    f.HomotopicRel g {∞} := by
  let B := growCycle A h
  let u (a : ℝ) : C(I,ℝ) := ⟨fun t => t.val*a,continuous_subtype_val.mul continuous_const⟩
  have hu {a : ℝ} (ha : 0 < a) (i : I) : 0 ≤ u a i := mul_nonneg i.property.1 ha.le
  let m : C(S B.d,Z) := ⟨F ∘ collapse (tube B b ∘ partialShrink A h c),
    F.continuous.comp (Collapse.continuous_collapse (he.comp (partial_open A h hc)))⟩
  have p : f.HomotopicRel m {∞} := by
    apply move_tube B F (fun i => tube B (u b i) ∘ partialShrink A h c)
      (mixed_open A h hc ho _ (hu hb))
    · have eq : tube B (u b 0) = offset B := by
        funext z
        change offset B (shrink (u b 0) z) = _
        rw [show u b 0 = 0 by simp [u],zero_shrink]
      intro x
      rw [eq,prod_eq]
      exact ef x
    · intro x
      rw [show u b 1 = b by simp [u]]
      rfl
  refine p.trans (ContinuousMap.HomotopicRel.symm ?_)
  apply move_tube B F (fun i => tube B b ∘ partialShrink A h (u c i))
    ((IsOpenEmbedding.id.prodMap he).comp (partial_family A h _ (hu hc)))
  · have eq : partialShrink A h (u c 0) = id := by
      funext z
      unfold partialShrink
      rw [show u c 0 = 0 by simp [u],zero_shrink]
      exact Homeomorph.symm_apply_apply _ _
    intro x
    rw [eq]
    exact eg x
  · intro x
    rw [show u c 1 = c by simp [u]]
    rfl

lemma eval_prod {A : Cycle G n K.K} {h : CanAdd G l}
    {f : Map G A.r A.q A.d K.K} {g : Map G (A.r+l) (A.q+l) (A.d+l) K.K}
    {c : ℝ} (hf : Formula A f c) (hs : Susp f g)
    {F} (H : Coordinates (growCycle A h) F) (x : S (A.d+l)) :
    F (collapse (prodTube A h c) x) = g.f x := by
  induction x using OnePoint.rec with
  | infty => exact H.1.trans g.based.symm
  | coe v =>
    obtain ⟨⟨w,y⟩,rfl⟩ := (Fin.appendHomeomorph A.d l).surjective v
    change F (CollapseSpec.inverse (prodTube A h c) (Fin.append w y)) = _
    by_cases hw : w ∈ range (tube A c)
    · obtain ⟨p,rfl⟩ := hw
      let z := (splitN A h).symm (p,y)
      have eq : prodTube A h c z = Fin.append (tube A c p) y := by
        unfold prodTube z
        rw [Homeomorph.apply_symm_apply]
      have e := Collapse.inside (prod_open A h hf.2.1).injective z
      rw [eq] at e
      rw [e]
      apply same_reads (H.2 z)
      have ev : vector (growCycle A h).data z = Fin.append (vector A.data p) y :=
        sumIso_val (A.data p.val.1) ⟨_,p.property⟩ y
      rw [ev]
      exact (hs _ y).2.2 _ (A.data p.val.1) (coords h) _ (coords_std h)
        (grow_order _ h) _ _ (hf.2.2.1 p)
    · have out : Fin.append w y ∉ range (prodTube A h c) := by
        rintro ⟨p,hp⟩
        exact hw ⟨(splitN A h p).1,congrArg (@Prod.fst (V A.d) (V l))
          ((Fin.appendHomeomorph A.d l).injective
            (a₁ := (tube A c (splitN A h p).1,(splitN A h p).2)) (a₂ := (w,y)) hp)⟩
      rw [Collapse.outside out,H.1]
      exact ((hs w y).1 (hf.2.2.2 w hw)).symm

lemma susp_path (hg : G ≠ .framed) {A : Cycle G n K.K} {h : CanAdd G l}
    {f : Map G A.r A.q A.d K.K} {g k : Map G (A.r+l) (A.q+l) (A.d+l) K.K}
    (hf : Collapse A f) (hs : Susp f g) (hk : Collapse (growCycle A h) k) :
    g.f.HomotopicRel k.f {∞} := by
  obtain ⟨c,hc⟩ := formula hf
  obtain ⟨b,hb⟩ := formula hk
  obtain ⟨F,H⟩ := coordinates hg hb
  exact round_path A h F hc.1 hc.2.1 hb.1 hb.2.1 (eval_prod hc hs H)
    (evaluate_collapse H hb)

def Represents (hg : G ≠ .framed) (i : C(K.K,X)) (A : Cycle G n K.K)
    (x : Stem G n X) : Prop :=
  0 < A.r ∧ ∃ f : Map G A.r A.q A.d K.K, Collapse A f ∧
    entry (G := G) (n := n) (X := X)
      ⟨K,i,A.r,A.q,A.d,A.size,⟨hg,A.fits,A.unitaryStage⟩,f⟩ = x

variable {hg : G ≠ .framed} {i : C(K.K,X)} {j : C(L.K,X)}
  {x y : Stem G n X} {A : Cycle G n K.K} {B : Cycle G n L.K}

lemma Represents.grown (p : Represents hg i A x) (hl : CanAdd G l) :
    Represents hg i (growCycle A hl) x := by
  obtain ⟨hr,f,hf,rfl⟩ := p
  let a : Admissible G A.r A.q := ⟨hg,A.fits,A.unitaryStage⟩
  let D := growCycle A hl
  have hd : 0 < D.r := Nat.add_pos_left hr _
  obtain ⟨g,hs⟩ := PTTransitions.susp_exists (K := K) a hl f
  obtain ⟨k,hk⟩ := collapse_exists D hg hd
  refine ⟨hd,k,hk,Eq.symm ?_⟩
  exact (PTTransitions.susp_entry i A.size a ⟨hg,D.fits,D.unitaryStage⟩ hl hs).trans
    (Quot.sound (Step.path (susp_path hg hf hs hk)))

lemma Represents.widened (p : Represents hg i A x) (hl : Room G l) :
    Represents hg i (widen A hl) x := by
  obtain ⟨hr,f,hf,rfl⟩ := p
  let a : Admissible G A.r A.q := ⟨hg,A.fits,A.unitaryStage⟩
  let D := widen A hl
  obtain ⟨g,hs⟩ := PTTransitions.inc_exists (K := K) a hl.1 f
  refine ⟨hr,g,?_,(PTTransitions.inc_entry i A.size a ⟨hg,D.fits,D.unitaryStage⟩ hl.1 hs).symm⟩
  obtain ⟨c,hc,ho,hi,he⟩ := formula hf
  refine ⟨rfl,rfl,rfl,c,hc,ho,?_,fun z hz => (hs z).1 (he z hz)⟩
  intro z
  refine ⟨_,HEq.rfl,?_⟩
  exact (hs (tube A c z)).2.2 _ (A.data z.val.1) (D.data z.val.1)
    ((widening A.q hl).carries _) _ _ (hi z)

lemma Represents.post (u : C(K.K,L.K)) (p : Represents hg (j.comp u) A x) :
    Represents hg j (relabel u A) x := by
  obtain ⟨hr,f,hf,rfl⟩ := p
  let a : Admissible G A.r A.q := ⟨hg,A.fits,A.unitaryStage⟩
  obtain ⟨g,hs⟩ := PTTransitions.label_exists a u f
  refine ⟨hr,g,?_,(PTTransitions.label_entry j A.size a u hs).symm⟩
  obtain ⟨c,hc,ho,hi,he⟩ := formula hf
  refine ⟨rfl,rfl,rfl,c,hc,ho,?_,fun z hz => (hs z).1 (he z hz)⟩
  exact fun z => ⟨_,HEq.rfl,(hs (tube A c z)).2.2 _ _ _ (hi z)⟩

lemma Represents.upgrade (p : Represents hg i A x) (m : ℕ) (hm : A.q ≤ m) :
    ∃ D : Cycle G n K.K, Represents hg i D x ∧ Upgrade (relabel i A) (relabel i D) m := by
  obtain ⟨k,l,h,j,hr,hq⟩ := large A hm
  exact ⟨_,(p.grown h).widened j,hr,hq,_,Result41.mapStab i (grows A h),
    Result41.mapStage i (widens _ j)⟩

lemma trace_eq {D : Cycle G n K.K} {T : Trace G n K.K}
    (ha : Collar T A 0) (hb : Collar T D 1) (hg : G ≠ .framed) (hr : 0 < T.r)
    {s t e : ℕ} {f : Map G r q d K.K} {g : Map G s t e K.K}
    (hf : Collapse A f) (hk : Collapse D g)
    (a : d = n+r) (b : e = n+s) (u : Admissible G r q) (v : Admissible G s t)
    (i : C(K.K,X)) :
    entry (G := G) (n := n) (X := X) ⟨K,i,r,q,d,a,u,f⟩ =
      entry ⟨K,i,s,t,e,b,v,g⟩ := by
  obtain ⟨_,_,_,da,qa,ra,_⟩ := id ha
  obtain ⟨_,_,_,db,qb,rb,_⟩ := id hb
  obtain ⟨df,rf,qf,_⟩ := id hf
  obtain ⟨dg,rg,qg,_⟩ := id hk
  have ed := df.symm.trans (da.trans (db.symm.trans dg))
  have eq := qf.symm.trans (qa.trans (qb.symm.trans qg))
  have er := rf.symm.trans (ra.trans (rb.symm.trans rg))
  subst er eq ed
  exact Quot.sound (Step.path (PTTrace.trace hg hr ha hb hf hk))

lemma Represents.same {D : Cycle G n K.K} (p : Represents hg i A x)
    (q : Represents hg i D y) (h : Direct A D) : x = y := by
  obtain ⟨T,ha,hb⟩ := h
  obtain ⟨hr,f,hf,rfl⟩ := p
  obtain ⟨_,g,hk,rfl⟩ := q
  obtain ⟨_,_,_,_,_,e,_⟩ := id ha
  exact trace_eq ha hb hg (e ▸ hr) hf hk _ _ _ _ i

lemma reflect_collar {T : Trace G n K.K} {z : ℝ} (hi : Function.Injective i)
    (h : Collar (Result41.mapTrace i T) (relabel i A) z) : Collar T A z := by
  obtain ⟨ε,l,r,d,q,k,H⟩ := h
  refine ⟨ε,l,r,d,q,k,fun s hs ht => ⟨(H s hs ht).1,fun x => ?_⟩⟩
  obtain ⟨w,a,b,c,e⟩ := (H s hs ht).2 x
  exact ⟨w,a,b,hi c,e⟩

lemma Represents.direct [T2Space X] (p : Represents hg i A x)
    (q : Represents hg j B y) (h : Direct (relabel i A) (relabel j B)) : x = y := by
  obtain ⟨T,ha,hb⟩ := h
  let := T.compact
  let U := range i ∪ range j ∪ range T.label
  have cu : IsCompact U :=
    ((isCompact_range i.continuous).union (isCompact_range j.continuous)).union
      (isCompact_range T.label.continuous)
  let : CompactSpace U := isCompact_iff_compactSpace.mp cu
  let M : Labels := ⟨TopCat.of U,inferInstanceAs (CompactSpace U),inferInstanceAs (T2Space U)⟩
  let k : C(M.K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let u : C(K.K,M.K) := ⟨fun z => ⟨i z,Or.inl (Or.inl (mem_range_self z))⟩,
    i.continuous.subtype_mk _⟩
  let v : C(L.K,M.K) := ⟨fun z => ⟨j z,Or.inl (Or.inr (mem_range_self z))⟩,
    j.continuous.subtype_mk _⟩
  let R : Trace G n M.K := { T with label :=
    ⟨fun z => ⟨T.label z,Or.inr (mem_range_self z)⟩,T.label.continuous.subtype_mk _⟩ }
  have inj : Function.Injective k := Subtype.val_injective
  exact (Represents.post (j := k) u p).same (Represents.post (j := k) v q)
    ⟨R,reflect_collar inj ha,reflect_collar inj hb⟩

lemma Represents.unique [T2Space X] (p : Represents hg i A x)
    (q : Represents hg j B y) (e : cls (relabel i A) = cls (relabel j B)) : x = y := by
  have H := bordant_common glue realize stages (Result41.exact_cls.mp e)
  obtain ⟨m,hm,ha,hb⟩ := (H.and ((eventually_ge_atTop A.q).and
    (eventually_ge_atTop B.q))).exists
  obtain ⟨D,p',hd⟩ := p.upgrade m ha
  obtain ⟨E,q',he⟩ := q.upgrade m hb
  exact p'.direct q' (hm _ _ hd he)

lemma presentation (hg : G ≠ .framed) (z : Classes G n X) :
    ∃ x : Stem G n X, ∃ (K : Labels) (i : C(K.K,X)) (A : Cycle G n K.K),
      cls (relabel i A) = z ∧ Represents hg i A x := by
  induction z using Quot.inductionOn with
  | _ C =>
    obtain ⟨D,hd,hr,_⟩ := Result41.evenStages C 1
    let := D.closed.1
    let K : Labels := ⟨TopCat.of D.M,inferInstanceAs (CompactSpace D.M),
      inferInstanceAs (T2Space D.M)⟩
    let E : Cycle G n K.K := { D with label := ContinuousMap.id D.M }
    obtain ⟨f,hf⟩ := collapse_exists E hg hr
    exact ⟨_,K,D.label,E,(Result41.cls_stable ⟨.add hd⟩).symm,hr,f,hf,rfl⟩

theorem forward : PTForwardSpec.forward := by
  intro G hg n X _
  choose c hc using (presentation (X := X) (n := n) hg)
  refine ⟨c,fun K i A hr => ⟨collapse_exists A hg hr,?_⟩⟩
  intro f hf
  obtain ⟨L,j,B,e,p⟩ := hc (cls (relabel i A))
  exact p.unique (i := j) (j := i) (B := A) ⟨hr,f,hf,rfl⟩ e

end IndexGeometry.TOP05.PTForward
