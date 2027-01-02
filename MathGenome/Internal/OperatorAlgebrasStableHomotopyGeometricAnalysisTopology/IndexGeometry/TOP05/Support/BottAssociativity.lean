import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottAssociativity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottBinary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
namespace IndexGeometry.TOP05.BottAssociativity
open BottAssociativitySpec BottBinarySpec BottLoopInverseSpec BottLoopInverse BottSpaceSpec
open ThomTowerSpec BottBinary Set Topology JointTopology.Bundles.Grass
open scoped unitInterval ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
/-- Fullness on fundamental groupoids gives a lift with both endpoints prescribed. -/
lemma liftPath (e : X ≃ₕ Y) {x y : X} (p : Path (e x) (e y)) :
    ∃ q : Path x y, (q.map e.toFun.continuous).Homotopic p := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let := E.fullyFaithfulFunctor.full
  obtain ⟨a,ha⟩ := E.functor.map_surjective (X := FundamentalGroupoid.mk x)
    (Y := FundamentalGroupoid.mk y) (Path.Homotopic.Quotient.mk p)
  change Path.Homotopic.Quotient x y at a
  induction a using Path.Homotopic.Quotient.ind with
  | mk q => exact ⟨q,Path.Homotopic.Quotient.exact ha⟩

variable {Z : Type} [TopologicalSpace Z]
abbrev BM (x : X) (z : Z) := {f : C(X,Z) // f x = z}

def pull {x : X} {y : Y} (z : Z) (f : C(X,Y)) (h : f x = y) : C(BM y z,BM x z) :=
  by
    refine ⟨fun a => ⟨a.val.comp f, (congrArg a.val h).trans a.property⟩,?_⟩
    exact ((ContinuousMap.continuous_precomp f).comp (continuous_subtype_val (p := fun a : C(Y,Z) => a y = z))).subtype_mk _

/-- Precomposition with a based deformation gives a deformation of based maps.
The tube argument only needs local compactness of the time interval. -/
lemma pullHom {x : X} {y : Y} (z : Z) (f : C(X,Y)) (g : C(Y,X))
    (hf : f x = y) (hg : g y = x) (D : C(I × X,X)) (d₀ : ∀ a, D (0,a) = g (f a))
    (d₁ : ∀ a, D (1,a) = a) (dx : ∀ t, D (t,x) = x) :
    ((pull z f hf).comp (pull z g hg)).Homotopic (.id _) := by
  let P : I × BM x z → C(X,Z) := fun a => a.2.val.comp (D.curry a.1)
  have cp : Continuous P := by
    apply ContinuousMap.continuous_compactOpen.mpr
    intro K hK V hV
    apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨t,b⟩ hb
    obtain ⟨W,_,w,_,tw,ks,s⟩ := generalized_tube_lemma (isCompact_singleton (x := t)) hK
      ((hV.preimage b.val.continuous).preimage D.continuous)
      (by rintro ⟨u,r⟩ ⟨(e : u = t),hr⟩; subst u; exact hb hr)
    obtain ⟨J,j,jt,jw⟩ := exists_compact_subset w (tw (mem_singleton _))
    refine ⟨interior J ×ˢ (Subtype.val ⁻¹' {a : C(X,Z) | MapsTo a (D '' (J ×ˢ K)) V}),
      ?_,isOpen_interior.prod ((ContinuousMap.isOpen_setOfPred_mapsTo
        ((j.prod hK).image D.continuous) hV).preimage continuous_subtype_val),jt,?_⟩
    · exact fun a ha r hr => ha.2 (mem_image_of_mem D (show (a.1,r) ∈ J ×ˢ K from
        ⟨interior_subset ha.1,hr⟩))
    · rintro _ ⟨a,ha,rfl⟩
      exact s ⟨jw ha.1,ks ha.2⟩
  have hp (a : I × BM x z) : P a x = z := by simp [P,dx,a.2.property]
  exact ⟨⟨⟨_,cp.subtype_mk hp⟩,fun a => Subtype.ext (ContinuousMap.ext fun b =>
    congrArg a.val (d₀ b)),fun a => Subtype.ext (ContinuousMap.ext fun b =>
    congrArg a.val (d₁ b))⟩⟩

lemma evalCont [CompactlyGeneratedSpace X] {f : X → C(Y,Z)} {g : X → Y}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => f a (g a) := by
  apply continuous_from_compactlyGeneratedSpace
  intro K _ _ _ p hp
  exact ((ContinuousMap.continuous_precomp (⟨_,hg.comp hp⟩ : C(K,Y))).comp
    (hf.comp hp)).eval continuous_id
end

section Squares
variable {X : Type} [TopologicalSpace X] {a b c d : X}
def avg (s t : I) : I := ⟨(s.val + t.val)/2, by
  constructor <;> linarith [s.property.1,t.property.1,s.property.2,t.property.2]⟩
lemma firstHalf (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) (avg t 0) = p t := by
  rw [Path.trans_apply,dite_eq_left (show (avg t 0).val ≤ 1/2 by
    simp only [avg,show (0 : I).val = 0 from rfl]; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  simp only [avg,show (0 : I).val = 0 from rfl]
  ring
lemma lastHalf (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) (avg 1 t) = q t := by
  rw [Path.trans_apply]
  simp only [avg,show (1 : I).val = 1 from rfl]
  split
  · rename_i h
    refine Eq.trans (congrArg p (show _ = (1 : I) from Subtype.ext ?_)) (p.target.trans (q.source.symm.trans (congrArg q (Subtype.ext ?_))))
    · change 2 * ((1 + t.val)/2) = 1; linarith [t.property.1]
    · change 0 = t.val; linarith [t.property.1]
  · congr 1
    apply Subtype.ext
    dsimp
    ring

lemma collapse (H : C(I × I,X)) (v : I) (e : ∀ t, H (t,v) = a)
    (j : I × I → I) (r : I × I → I) (hr : Continuous r) (z : I × I) (hz : r z = v) :
    ContinuousAt (fun w => H (j w,r w)) z := by
  rw [continuousAt_def]
  intro S hs
  simp only [hz,e] at hs
  obtain ⟨V,hv,vo,av⟩ := mem_nhds_iff.mp hs
  obtain ⟨_,W,_,wo,i,k,h⟩ := generalized_tube_lemma
    (isCompact_univ (X := I)) (isCompact_singleton (x := v)) (vo.preimage H.continuous)
    (by rintro ⟨t,u⟩ ⟨_,(hu : u = v)⟩; subst u; change H (t,v) ∈ V; exact (e t).symm ▸ av)
  exact Filter.mem_of_superset (hr.continuousAt (wo.mem_nhds (hz.symm ▸ k (mem_singleton _))))
    fun w hw => hv (h ⟨i (mem_univ (j w)),hw⟩)

/-- At fixed average coordinate, interpolate between the two routes around the
square. At the two exceptional corners the path homotopy is constant in this
coordinate, so continuity follows from the tube argument in `collapse`. -/
def angle (z : I × I) : I := projIcc 0 1 zero_le_one
  (min z.2.val (1-z.1.val) / (min z.2.val (1-z.1.val) + min z.1.val (1-z.2.val)))

lemma square (p : Path a b) (r : Path b d) (l : Path a c) (q : Path c d)
    (h : (p.trans r).Homotopic (l.trans q)) :
    ∃ S : C(I × I,X), ∀ t, S (t,0) = p t ∧ S (1,t) = r t ∧
      S (0,t) = l t ∧ S (t,1) = q t := by
  obtain ⟨H⟩ := h
  let m := fun z : I × I => avg z.1 z.2
  have cm : Continuous m := by unfold m avg; fun_prop
  have cont : Continuous fun z => H (angle z,m z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h₀ : m z = 0
    · exact collapse H.toContinuousMap 0 H.source angle m cm z h₀
    by_cases h₁ : m z = 1
    · exact collapse H.toContinuousMap 1 H.target angle m cm z h₁
    have ne : min z.2.val (1-z.1.val) + min z.1.val (1-z.2.val) ≠ 0 := by
      have v : (z.1.val + z.2.val)/2 ≠ 0 := fun e => h₀ (Subtype.ext e)
      have w : (z.1.val + z.2.val)/2 ≠ 1 := fun e => h₁ (Subtype.ext e)
      rw [min_def,min_def]
      split_ifs <;> intro bad <;> first | apply v; linarith | apply w; linarith
    have cj : ContinuousAt angle z := by unfold angle; fun_prop (disch := assumption)
    exact H.continuous.continuousAt.comp (cj.prodMk_nhds cm.continuousAt)
  refine ⟨⟨_,cont⟩,fun t => ?_⟩
  change H (angle (t,0),avg t 0) = _ ∧ H (angle (1,t),avg 1 t) = _ ∧
    H (angle (0,t),avg 0 t) = _ ∧ H (angle (t,1),avg t 1) = _
  have e₀ : avg 0 t = avg t 0 := Subtype.ext (by simp [avg,add_comm])
  have e₁ : avg t 1 = avg 1 t := Subtype.ext (by simp [avg,add_comm])
  have x : angle (t,0) = 0 := by
    simp [angle,min_eq_left (sub_nonneg.mpr t.property.2)]
  have y : angle (1,t) = 0 := by
    simp [angle,min_eq_right t.property.1]
  rw [x,y,H.apply_zero,H.apply_zero,e₀,e₁]
  refine ⟨firstHalf p r t,lastHalf p r t,?_,?_⟩
  · by_cases ht : t.val = 0
    · rw [show t = 0 from Subtype.ext ht,show avg 0 0 = 0 from Subtype.ext (by norm_num [avg]),H.source,l.source]
    have u : angle (0,t) = 1 := by
      simp [angle,min_eq_left t.property.2,min_eq_left (sub_nonneg.mpr t.property.2),div_self ht]
    rw [u,H.apply_one]; exact firstHalf l q t
  · by_cases ht : t.val = 1
    · rw [show t = 1 from Subtype.ext ht,show avg 1 1 = 1 from Subtype.ext (by norm_num [avg]),H.target,q.target]
    have u : angle (t,1) = 1 := by
      simp [angle,min_eq_right (show 1-t.val ≤ 1 by linarith [t.property.1]),
        min_eq_right t.property.1,div_self (sub_ne_zero.mpr (Ne.symm ht))]
    rw [u,H.apply_one]; exact lastHalf l q t

lemma twoSquares {Y : Type} [TopologicalSpace Y] (e : Y ≃ₕ X)
    {u v : Y} (l : Path (e u) a) (r : Path (e v) b) (L : Path a c) (R : Path b c) :
    ∃ (p : Path u v) (S T : C(I × I,X)), ∀ t,
      S (t,0) = e (p t) ∧ S (0,t) = l t ∧ S (1,t) = r t ∧ S (t,1) = T (t,0) ∧
      T (0,t) = L t ∧ T (1,t) = R t ∧ T (t,1) = c := by
  let q := L.trans R.symm
  obtain ⟨p,hp⟩ := liftPath e ((l.trans q).trans r.symm)
  have aux {x y z : X} (f : Path x y) (g : Path z y) :
      ((f.trans g.symm).trans g).Homotopic f :=
    (Path.Homotopic.trans_assoc _ _ _).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.symm_trans _)).trans
        (Path.Homotopic.trans_refl _))
  obtain ⟨S,hS⟩ := square (p.map e.toFun.continuous) r l q
    ((hp.hcomp (.refl _)).trans (aux _ _))
  obtain ⟨T,hT⟩ := square q R L (.refl c) ((aux L R).trans (Path.Homotopic.trans_refl _).symm)
  exact ⟨p,S,T,fun t => ⟨(hS t).1,(hS t).2.2.1,(hS t).2.1,
    (hS t).2.2.2.trans (hT t).1.symm,(hT t).2.2.1,(hT t).2.1,(hT t).2.2.2⟩⟩
end Squares

abbrev Triple (X : Type) := X × X × X

/-- The ordinary cube is a retract of the fourth power. We apply the square
theorem a second time with the compact exhaustion by finite Grassmannians. -/
lemma buCube (B : BU) : CompactlyGeneratedSpace (Triple B.Space) := by
  let := B.tower.cw
  let := bu_square B
  let K (n : ℕ) := ⋃ i : Fin (n+1) × Fin (n+1),
    range fun w : Plane ℂ i.1.val ↑i.2.val => B.tower.inc i.1.val (extendPlane le_top w)
  have m : Monotone K := by
    intro i j h x hx
    obtain ⟨⟨r,N⟩,w,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(r.castLE (by omega),N.castLE (by omega)),w,rfl⟩
  have k (n) : IsCompact (K n) := by
    apply isCompact_iUnion
    rintro ⟨r,N⟩
    let := Schubert.compact_planes ℂ r.val N.val
    obtain ⟨M,_⟩ := Schubert.ordinary ℂ
    exact isCompact_range ((B.tower.emb r.val).continuous.comp
      ((M r.val).stages N.val).choose_spec.2.2.1.continuous)
  have gen : CompactlyGeneratedSpace ((B.Space × B.Space) × B.Space × B.Space) := by
    apply generated_square (fun n => K n ×ˢ K n) (fun _ _ h => prod_mono (m h) (m h))
    · intro S h
      let T := Prod.fst '' S ∪ Prod.snd '' S
      have ht : IsCompact T := (h.image continuous_fst).union (h.image continuous_snd)
      let := isCompact_iff_compactSpace.mp ht
      obtain ⟨r,g,hg⟩ := B.stages.2.2 T ⟨_,continuous_subtype_val⟩
      obtain ⟨N,q,hq⟩ := Grassmann.reduction.1 ℂ r T g
      have sub : T ⊆ K (r+N) := fun x hx => mem_iUnion.mpr
        ⟨(⟨r,by omega⟩,⟨N,by omega⟩),q ⟨x,hx⟩,
          (congrArg (B.tower.inc r) (hq ⟨x,hx⟩)).trans (hg ⟨x,hx⟩)⟩
      exact ⟨_,fun x hx => ⟨sub (.inl (mem_image_of_mem _ hx)),sub (.inr (mem_image_of_mem _ hx))⟩⟩
    · exact fun n => (k n).prod (k n)
  apply compactlyGeneratedSpace_of_continuous_maps
  intro Y _ f h
  have c : Continuous fun a : (B.Space × B.Space) × B.Space × B.Space => f (a.1.1,a.2) :=
    continuous_from_compactlyGeneratedSpace _ fun _ _ _ _ p hp => h _ _
      (hp.fst.fst.prodMk hp.snd)
  exact c.comp ((continuous_fst.prodMk (continuous_const (y := B.pt))).prodMk continuous_snd)

attribute [local instance] BottLoopInverse.unionTopology
variable (U : StageUnion)

/-- Triples in the union with final topology for the simultaneous stages. -/
structure Trip where
  x : U.S
  y : U.S
  z : U.S

def stage (k : ℕ) (a : Triple (Loops k)) : Trip U :=
  ⟨U.j k a.1,U.j k a.2.1,U.j k a.2.2⟩
instance tripTop : TopologicalSpace (Trip U) :=
  ⨆ k, TopologicalSpace.coinduced (stage U k) inferInstance

lemma stageCont (k : ℕ) : Continuous (stage U k) :=
  continuous_iSup_rng (i := k) continuous_coinduced_rng

lemma fromTrip {Y : Type} [TopologicalSpace Y] {f : Trip U → Y} :
    Continuous f ↔ ∀ k, Continuous (f ∘ stage U k) := by
  simp only [continuous_iSup_dom,continuous_coinduced_dom]

lemma intoTrip {X : Type} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    (c : columns) (l : loopFiber) {f : X → Trip U}
    (hx : Continuous fun x => (f x).x) (hy : Continuous fun x => (f x).y)
    (hz : Continuous fun x => (f x).z) : Continuous f := by
  apply continuous_from_compactlyGeneratedSpace
  intro K _ _ _ p hp
  obtain ⟨i,a⟩ := bounded U ⟨_,hx.comp hp⟩
  obtain ⟨j,b⟩ := bounded U ⟨_,hy.comp hp⟩
  obtain ⟨k,d⟩ := bounded U ⟨_,hz.comp hp⟩
  let n := i+j+k+1
  have lift (g : K → U.S) (cg : Continuous g) (m : ℕ) (hm : m ≤ n)
      (e : ∀ x, g x ∈ range (U.j m)) : ∃ q : C(K,Loops n), ∀ x, U.j n (q x) = g x := by
    choose q hq using fun x => stage_mono U hm (e x)
    exact ⟨⟨q,(stage_embedding U c l n (by unfold n; omega)).isEmbedding.continuous_iff.mpr
      (cg.congr fun x => (hq x).symm)⟩,hq⟩
  obtain ⟨u,hu⟩ := lift _ (hx.comp hp) i (by unfold n; omega) a
  obtain ⟨v,hv⟩ := lift _ (hy.comp hp) j (by unfold n; omega) b
  obtain ⟨w,hw⟩ := lift _ (hz.comp hp) k (by unfold n; omega) d
  apply ((stageCont U n).comp (u.continuous.prodMk (v.continuous.prodMk w.continuous))).congr
  intro x
  simp only [Function.comp_apply,stage,hu,hv,hw]

lemma covers (x : Trip U) : ∃ k a, stage U k a = x := by
  obtain ⟨i,a,ha⟩ := U.cover x.x
  obtain ⟨j,b,c,hb,hc⟩ := pair_stage U x.y x.z
  obtain ⟨u,hu⟩ := stage_mono U (le_max_left i j) ⟨a,ha⟩
  obtain ⟨v,hv⟩ := stage_mono U (le_max_right i j) ⟨b,hb⟩
  obtain ⟨w,hw⟩ := stage_mono U (le_max_right i j) ⟨c,hc⟩
  exact ⟨_,(u,v,w),by simp only [stage,hu,hv,hw]⟩

lemma parameter {Y : Type} [TopologicalSpace Y] (f : I × Trip U → Y)
    (h : ∀ k, Continuous fun a : I × Triple (Loops k) => f (a.1,stage U k a.2)) :
    Continuous f := by
  have cf (x : Trip U) : Continuous fun t => f (t,x) := by
    obtain ⟨k,a,rfl⟩ := covers U x
    exact (h k).comp (continuous_id.prodMk continuous_const)
  let g (x : Trip U) : C(I,Y) := ⟨_,cf x⟩
  have cg : Continuous g := (fromTrip U).mpr fun k =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((h k).comp continuous_swap)
  exact (cg.comp continuous_snd).eval continuous_fst

def baseTrip : Trip U := ⟨U.e,U.e,U.e⟩
def diag {X : Type} (x : X) : Triple X := (x,x,x)
def tripleMap {B : BU} (L : U.S → B.Space) (x : Trip U) : Triple B.Space :=
  (L x.x,L x.y,L x.z)

variable {B : BU} (F : BottMaps B) (L : U.S → B.Space)
  (res : ∀ k a, L (U.j k a) = F.map k a)

include res in
lemma mappingEquiv (c : columns) (l : loopFiber) (R : Inverse B U L) :
    ∃ e : BM (diag B.pt) B.pt ≃ₕ BM (baseTrip U) B.pt,
      ∀ a x, (e a).val x = a.val (tripleMap (B := B) U L x) := by
  let := buCube B
  have hL := continuous_L U F L res
  have g := continuous_inverse_map U L R
  let f : C(Trip U,Triple B.Space) := ⟨tripleMap (B := B) U L,(fromTrip U).mpr fun k =>
    let w := hL.comp (continuous_stage U k)
    (w.comp continuous_fst).prodMk ((w.comp continuous_snd.fst).prodMk
      (w.comp continuous_snd.snd))⟩
  let i : C(Triple B.Space,Trip U) := ⟨fun a => ⟨R.g a.1,R.g a.2.1,R.g a.2.2⟩,
    intoTrip U c l (g.comp continuous_fst) (g.comp continuous_snd.fst) (g.comp continuous_snd.snd)⟩
  have hf : f (baseTrip U) = diag B.pt := by
    simp [f,tripleMap,baseTrip,diag,point_L U F L res]
  have hi : i (diag B.pt) = baseTrip U := by simp [i,diag,R.point,baseTrip]
  let H : C(I × Triple B.Space,Triple B.Space) := ⟨fun z =>
    (R.H (z.1,z.2.1),R.H (z.1,z.2.2.1),R.H (z.1,z.2.2.2)),by fun_prop⟩
  have hd := continuous_deformation U L R
  let D : C(I × Trip U,Trip U) := ⟨fun z =>
    ⟨R.D (z.1,z.2.x),R.D (z.1,z.2.y),R.D (z.1,z.2.z)⟩,by
      apply parameter
      intro k
      let := loops_first k
      have w := continuous_stage U k
      exact intoTrip U c l
        (hd.comp (continuous_fst.prodMk (w.comp continuous_snd.fst)))
        (hd.comp (continuous_fst.prodMk (w.comp continuous_snd.snd.fst)))
        (hd.comp (continuous_fst.prodMk (w.comp continuous_snd.snd.snd)))⟩
  refine ⟨⟨pull B.pt f hf,pull B.pt i hi,pullHom _ i f hi hf H ?_ ?_ ?_,
    pullHom _ f i hf hi D ?_ ?_ ?_⟩,fun a x => rfl⟩
  all_goals intro a; simp [H,D,i,f,tripleMap,diag,baseTrip,R.start,R.finish,R.fixed,R.left,R.right,R.based]

abbrev MSpace (B : BU) := BM (baseTrip U) B.pt
lemma same {p q : MSpace U B}
    (h : ∀ k a b c, p.val (stage U k (a,b,c)) = q.val (stage U k (a,b,c))) : p = q := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  obtain ⟨k,⟨a,b,c⟩,rfl⟩ := covers U x
  exact h k a b c

/-- Compatible families give a single path in the based mapping space.
Injectivity at a common later stage makes the representative immaterial. -/
lemma descendPath (B : BU) (P : ∀ k, I → Loops k → Loops k → Loops k → B.Space)
    (cp : ∀ k, Continuous fun z : I × Triple (Loops k) => P k z.1 z.2.1 z.2.2.1 z.2.2.2)
    (bp : ∀ k t, P k t (Path.refl _) (Path.refl _) (Path.refl _) = B.pt)
    (sp : ∀ k t a b c, P (k+1) t (U.i k a) (U.i k b) (U.i k c) = P k t a b c) :
    ∃ f : C(I,MSpace U B), ∀ k t a b c, (f t).val (stage U k (a,b,c)) = P k t a b c := by
  have lift {k n : ℕ} (le : k ≤ n) (a b c : Loops k) :
      ∃ u v w, stage U n (u,v,w) = stage U k (a,b,c) ∧ ∀ t, P n t u v w = P k t a b c := by
    induction le with
    | refl => exact ⟨a,b,c,rfl,fun _ => rfl⟩
    | @step m _ ih =>
      obtain ⟨u,v,w,h,e⟩ := ih
      exact ⟨U.i m u,U.i m v,U.i m w,by simpa only [stage,U.compat] using h,
        fun t => (sp _ _ _ _ _).trans (e t)⟩
  choose n a ha using covers U
  let G := fun z : I × Trip U => P (n z.2) z.1 (a z.2).1 (a z.2).2.1 (a z.2).2.2
  have eq (k t u v w) : G (t,stage U k (u,v,w)) = P k t u v w := by
    let x := stage U k (u,v,w)
    obtain ⟨a₁,b₁,c₁,h₁,e₁⟩ := lift (le_max_left (n x) k) (a x).1 (a x).2.1 (a x).2.2
    obtain ⟨a₂,b₂,c₂,h₂,e₂⟩ := lift (le_max_right (n x) k) u v w
    have h := h₁.trans ((ha x).trans h₂.symm)
    have ea := U.inj _ (congrArg Trip.x h)
    have eb := U.inj _ (congrArg Trip.y h)
    have ec := U.inj _ (congrArg Trip.z h)
    change a₁ = a₂ at ea
    change b₁ = b₂ at eb
    change c₁ = c₂ at ec
    subst a₂ b₂ c₂
    exact (e₁ t).symm.trans (e₂ t)
  have cg : Continuous G := parameter U G fun k => (cp k).congr fun z =>
    (eq k z.1 z.2.1 z.2.2.1 z.2.2.2).symm
  let g : C(I × Trip U,B.Space) := ⟨G,cg⟩
  have base (t) : g.curry t (baseTrip U) = B.pt := by
    have h := (eq 1 t (Path.refl _) (Path.refl _) (Path.refl _)).trans (bp _ _)
    simp only [stage,U.unit] at h
    exact h
  exact ⟨⟨_,g.curry.continuous.subtype_mk base⟩,eq⟩

lemma pathEval {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactlyGeneratedSpace X] (p : C(I,C(X,Y))) :
    Continuous fun a : I × X => p a.1 a.2 := by
  let g (x : X) : C(I,Y) := ⟨fun t => p t x, (continuous_eval_const x).comp p.continuous⟩
  have h : Continuous g := by
    apply continuous_from_compactlyGeneratedSpace
    intro K _ _ _ q hq
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((ContinuousMap.continuous_precomp (⟨q,hq⟩ : C(K,X))).comp
      (p.continuous.comp continuous_snd)).eval continuous_fst
  exact (h.comp continuous_snd).eval continuous_fst

def realizeSquare (k : ℕ) (S : C(I × I,MSpace U B)) :
    C(I × I × Triple (Loops k),B.Space) := by
  let := loops_first k
  refine ⟨fun z => (S (z.1,z.2.1)).val (stage U k z.2.2),?_⟩
  exact evalCont (continuous_subtype_val.comp (S.continuous.comp
    (continuous_fst.prodMk continuous_snd.fst))) ((stageCont U k).comp continuous_snd.snd)

def edge {X : Type} [TopologicalSpace X] (f : C(I,X)) {x y : X} (a : f 0 = x) (b : f 1 = y) :
    Path x y := ⟨f,a,b⟩

theorem existence : BottAssociativitySpec.existence := by
  intro _ col lf _ _ _ _ B F U L res R m _ unit assoc compat A
  obtain ⟨e,he⟩ := mappingEquiv U F L res col lf R
  have ss : A.sum (B.pt,B.pt) = B.pt := (A.units.1 B.pt).1.symm.trans (A.units.2 0).1
  have hh (k t) : A.H k (t,Path.refl _,Path.refl _) = B.pt := by
    rw [(A.traces _ _ _).1,F.unit,(A.units.2 _).1]
  let u : BM (diag B.pt) B.pt :=
    ⟨⟨fun x => A.sum (A.sum (x.1,x.2.1),x.2.2),by fun_prop⟩,by simp [diag,ss]⟩
  let v : BM (diag B.pt) B.pt :=
    ⟨⟨fun x => A.sum (x.1,A.sum (x.2.1,x.2.2)),by fun_prop⟩,by simp [diag,ss]⟩
  have hs (k t a b) := A.coherent k a b _ _ (U.standard k a) (U.standard k b) t
  have fs (k a) := F.stable k a _ (U.standard k a)
  obtain ⟨l,hl⟩ := descendPath U B (fun k t a b c => A.sum (A.H k (t,a,b),F.map k c))
    (by intro k; fun_prop) (by intro k t; rw [hh,F.unit,ss])
    (by intro k t a b c; rw [hs,fs])
  obtain ⟨r,hr⟩ := descendPath U B (fun k t a b c => A.sum (F.map k a,A.H k (t,b,c)))
    (by intro k; fun_prop) (by intro k t; rw [hh,F.unit,ss])
    (by intro k t a b c; rw [hs,fs])
  obtain ⟨s,hs'⟩ := descendPath U B (fun k t a b c => A.H k (t,m k (a,b),c))
    (by intro k; fun_prop) (by intro k t; rw [(unit _ _).1,hh])
    (by intro k t a b c; rw [← compat,hs])
  obtain ⟨w,hw⟩ := descendPath U B (fun k t a b c => A.H k (t,a,m k (b,c)))
    (by intro k; fun_prop) (by intro k t; rw [(unit _ _).1,hh])
    (by intro k t a b c; rw [← compat,hs])
  have l0 : l 0 = e u := by
    apply same U
    intro k a b c
    rw [hl,he,(A.product _ _ _).1]
    simp only [tripleMap,stage,res,u,ContinuousMap.coe_mk]
  have r0 : r 0 = e v := by
    apply same U
    intro k a b c
    rw [hr,he,(A.product _ _ _).1]
    simp only [tripleMap,stage,res,v,ContinuousMap.coe_mk]
  have l1 : l 1 = s 0 := by
    apply same U
    intro k a b c
    rw [hl,hs',(A.product _ _ _).2,(A.product _ _ _).1]
  have r1 : r 1 = w 0 := by
    apply same U
    intro k a b c
    rw [hr,hw,(A.product _ _ _).2,(A.product _ _ _).1]
  have sw : w 1 = s 1 := by
    apply same U
    intro k a b c
    rw [hw,hs',(A.product _ _ _).2,(A.product _ _ _).2,assoc]
  obtain ⟨p,S,T,faces⟩ := twoSquares e (edge l l0 l1) (edge r r0 r1)
    (edge s rfl rfl) (edge w rfl sw)
  let := buCube B
  let P : C(I,C(Triple B.Space,B.Space)) :=
    ⟨fun t => (p t).val,continuous_subtype_val.comp p.continuous⟩
  refine ⟨⟨_,pathEval P⟩,?_,fun k b => realizeSquare U k (if b then T else S),?_,?_⟩
  · constructor
    · intro x y z
      simp only [ContinuousMap.coe_mk,P,p.source,p.target]
      exact ⟨rfl,rfl⟩
    · exact fun t => (p t).property
  · intro k a b c t
    obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := faces t
    change S (0,t) = l t at a₁
    change S (1,t) = r t at a₂
    change T (0,t) = s t at a₄
    change T (1,t) = w t at a₅
    simp only [realizeSquare,ContinuousMap.coe_mk,Bool.false_eq_true,↓reduceIte,
      a₀,a₁,a₂,a₃,a₄,a₅,a₆,he,hl,hr,hs',hw,P]
    simp only [tripleMap,stage,res,(A.product _ _ _).2,and_self]
  · intro k a b c d f g ha hb hc i t u
    simp only [realizeSquare,ContinuousMap.coe_mk,stage,pad_eq ha U,pad_eq hb U,pad_eq hc U]

end IndexGeometry.TOP05.BottAssociativity
