import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTOperations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTransitions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_1

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.PTOperations
open BordismSpec StructuredZeroSpec Result44Spec StructuredZeroCore PTTransitions
open Result41.Blocks (sum frame ordered_sum)
open Result44.NormalMap StructuredPerturbation
open FramedCollapseSpec (S)
open FramedCollapse (pair pair_continuous pair_quotient split)

variable {G : StructureGroup} {n m r s q p d e : ℕ} {X Y : TopCat.{0}} {K L : Labels}

lemma raiseStage (i : C(K.K,X)) (h : d = n+r) (a : Admissible G r q)
    (f : Map G r q d K.K) {R Q : ℕ} (b : Admissible G R Q)
    (hr : r ≤ R) (hq : q + (R-r) ≤ Q) :
    ∃ g : Map G R Q (n+R) K.K,
      entry ⟨K,i,R,Q,n+R,rfl,b,g⟩ = entry ⟨K,i,r,q,d,h,a,f⟩ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left] at hq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hl (e : G = .U) : Even l := by
    have h₁ := (a.2.2 e).1
    have h₂ := (b.2.2 e).1
    simp only [Nat.even_iff] at *
    omega
  have hk (e : G = .U) : Even k := by
    have h₁ := (a.2.2 e).2.add (hl e)
    have h₂ := (b.2.2 e).2
    simp only [Nat.even_iff] at *
    omega
  have c : Admissible G (r+l) (q+l) :=
    ⟨a.1,Nat.add_le_add_right a.2.1 _,fun e => ⟨(b.2.2 e).1,(a.2.2 e).2.add (hl e)⟩⟩
  obtain ⟨g,hg⟩ := susp_exists a hl f
  obtain ⟨w,hw⟩ := inc_exists c hk g
  have eq := (susp_entry i h a c hl hg).trans (inc_entry i (by omega) c b hk hw)
  -- Transport the last representative along the dimension equality.
  have aux (D : ℕ) (hd : D = n+(r+l)) : ∃ u : Map G (r+l) (q+l+k) D K.K,
      entry ⟨K,i,r+l,q+l+k,D,hd,b,u⟩ = entry ⟨K,i,r,q,d,h,a,f⟩ := by
    have ed : D = d+l := by omega
    subst ed
    exact ⟨w,eq.symm⟩
  exact aux _ rfl

lemma evenStage (x : Stem G n X) : ∃ s : Stage G n X, Even s.r ∧ entry s = x := by
  obtain ⟨⟨K,i,r,q,d,h,a,f⟩,rfl⟩ := Quot.exists_rep x
  have b : Admissible G (r+r) (q+q) :=
    ⟨a.1,Nat.add_le_add a.2.1 a.2.1,fun _ => ⟨⟨r,rfl⟩,⟨q,rfl⟩⟩⟩
  obtain ⟨g,hg⟩ := raiseStage i h a f b (by omega) (by have := a.2.1; omega)
  exact ⟨⟨K,i,_,_,_,rfl,b,g⟩,⟨r,rfl⟩,hg⟩

theorem common_stage : PTOperationsSpec.common_stage := by
  intro G _ n X _ x y
  obtain ⟨⟨K,i,r,q,d,h,a,f⟩,rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨L,j,s,p,e,k,b,g⟩,rfl⟩ := Quot.exists_rep y
  let M : Labels := ⟨TopCat.of (K.K ⊕ L.K),inferInstanceAs (CompactSpace (K.K ⊕ L.K)),
    inferInstanceAs (T2Space (K.K ⊕ L.K))⟩
  let u : C(K.K,M.K) := ⟨Sum.inl,continuous_inl⟩
  let v : C(L.K,M.K) := ⟨Sum.inr,continuous_inr⟩
  let w : C(M.K,X) := ⟨Sum.elim i j,i.continuous.sumElim j.continuous⟩
  obtain ⟨F,hF⟩ := label_exists (L := M) a u f
  obtain ⟨H,hH⟩ := label_exists (L := M) b v g
  let R := r+s+1
  let Q := q+p+R
  have c : Admissible G (R+R) (Q+Q) :=
    ⟨a.1,by unfold Q; omega,fun _ => ⟨⟨R,rfl⟩,⟨Q,rfl⟩⟩⟩
  obtain ⟨A,hA⟩ := raiseStage w h a F c (by unfold R; omega) (by unfold Q; omega)
  obtain ⟨B,hB⟩ := raiseStage w k b H c (by unfold R; omega) (by unfold Q; omega)
  exact ⟨M,w,_,_,_,rfl,c,⟨0,by unfold R; omega⟩,A,B,
    hA.trans (label_entry w h a u hF).symm,hB.trans (label_entry w k b v hH).symm⟩

lemma add_ok (a : Admissible G r q) (b : Admissible G s p) : Admissible G (r+s) (q+p) :=
  ⟨a.1,Nat.add_le_add a.2.1 b.2.1,fun h =>
    ⟨(a.2.2 h).1.add (b.2.2 h).1,(a.2.2 h).2.add (b.2.2 h).2⟩⟩

abbrev joined (P : Grass G r q) (Q : Grass G s p) :=
  sum (selfDatum P) (selfDatum Q)

lemma self_sign (P : Grass G r q) (u : Module.Basis (Fin r) ℝ P.space) :
    orient (selfDatum P) u = P.sign u := by
  have h : u.map (selfDatum P).iso = u := by ext; rfl
  exact congrArg P.sign h

/-- The product orientation and the two block inclusions determine the output plane. -/
lemma ordered_plane {a : Datum G r d q} {b : Datum G s e p}
    {c : Datum G (r+s) (d+e) (q+p)} (h : OrderedSum a b c rfl rfl) :
    c.plane = (joined a.plane b.plane).plane := by
  let u := Result41.Blocks.reference a
  let v := Result41.Blocks.reference b
  obtain ⟨w,hs,_,hw⟩ := h.2.2 u v
  apply plane_ext (w.map c.iso)
    ((frame (u.map a.iso) (v.map b.iso)).map (joined a.plane b.plane).iso)
  · erw [Result41.Blocks.iso_frame (selfDatum a.plane) (selfDatum b.plane) (u.map a.iso) (v.map b.iso)]
    simp only [resize,Fin.cast_refl,Function.comp_id,id_eq] at hw
    intro i
    cases i using Fin.addCases with
    | left j =>
      obtain ⟨z,hz,ez⟩ := h.2.1 (u j) 0
      simp only [resize,Fin.cast_refl,Function.comp_id,map_zero,Submodule.coe_zero] at hz ez
      have eq : w (Fin.castAdd s j) = z := Subtype.ext (by rw [hw,Fin.append_left,hz])
      rw [Module.Basis.map_apply,eq,ez,Result41.Blocks.frame_l]
      rfl
    | right j =>
      obtain ⟨z,hz,ez⟩ := h.2.1 0 (v j)
      simp only [resize,Fin.cast_refl,Function.comp_id,map_zero,Submodule.coe_zero] at hz ez
      have eq : w (Fin.natAdd r j) = z := Subtype.ext (by rw [hw,Fin.append_right,hz])
      rw [Module.Basis.map_apply,eq,ez,Result41.Blocks.frame_r]
      rfl
  · change orient c w = orient (sum (selfDatum a.plane) (selfDatum b.plane)) _
    rw [hs,Result41.Blocks.sign,self_sign,self_sign]
    rfl

lemma zero_vector {P : Grass G 0 q} {v : V q} (h : v ∈ P.space) : v = 0 := by
  let b := Module.finBasisOfFinrankEq ℝ _ P.rank
  have e : (⟨v,h⟩ : P.space) = 0 := b.equivFun.injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val e

/-- On the finite charts use the ordered sum family. At rank zero the two
positive oriented bases supplied by the input charts give a positive empty basis. -/
lemma finitePair (a : Admissible G r q) (b : Admissible G s p)
    (D : FiberTarget G r q K.K) (E : FiberTarget G s p L.K)
    (P : D.T → Grass G r q) (Q : E.T → Grass G s p)
    (x : D.T → K.K) (y : E.T → L.K)
    (h : ∀ t : D.T, Reads (D.e.symm ↑t) (P t) (D.v t) (x t))
    (k : ∀ t : E.T, Reads (E.e.symm ↑t) (Q t) (E.v t) (y t)) :
    ∃ F : C(D.T × E.T,Target G (r+s) (q+p) (pairLabels K L).K), ∀ t : D.T × E.T,
      Reads (F t) (joined (P t.1) (Q t.2)).plane
        (Fin.append (D.v t.1) (E.v t.2)) (x t.1,y t.2) := by
  obtain ⟨hf,cx⟩ := finite_family a D P x h
  obtain ⟨hg,cy⟩ := finite_family b E Q y k
  let A := fun t : D.T × E.T => joined (P t.1) (Q t.2)
  have ha : Family A := Result41.Blocks.family
    (DeformationTrace.family_comp hf continuous_fst)
    (DeformationTrace.family_comp hg continuous_snd)
  let label : C(D.T × E.T,(pairLabels K L).K) := ⟨Prod.map x y,cx.prodMap cy⟩
  by_cases hr : 0 < r+s
  · refine family_reads ha (add_ok a b) hr label
      ⟨_,(Fin.appendHomeomorph q p).continuous.comp
        (D.proper.continuous.prodMap E.proper.continuous)⟩ ?_
    intro t
    exact (Result41.Blocks.pair (P t.1).space (Q t.2).space
      (⟨_,(h t.1).1⟩,⟨_,(k t.2).1⟩)).property
  have er : r = 0 := by omega
  have es : s = 0 := by omega
  subst r s
  have hz (t : D.T × E.T) : Fin.append (D.v t.1) (E.v t.2) = 0 := by
    rw [zero_vector (h t.1).1,zero_vector (k t.2).1]
    ext i
    cases i using Fin.addCases <;> simp
  simp only [hz]
  let := stage_compact G (0+0) (q+p)
  let := stage_haus G (0+0) (q+p)
  suffices ∃ f : C(D.T × E.T,stage G (0+0) (q+p)), ∀ t, Chart (A t).plane 0 (f t) by
    obtain ⟨f,hf⟩ := this
    exact centers_of_chart A label f hf
  cases G with
  | O => exact chart_O ha
  | U => exact chart_U ((add_ok a b).2.2 rfl).2 ha
  | framed => exact (a.1 rfl).elim
  | SO =>
    obtain ⟨c,_,_⟩ := frame_factor (0 : V 0 →ₗ[ℝ] V (q+p))
      (fun _ _ _ => Subsingleton.elim _ _)
    refine ⟨ContinuousMap.const _ (oval c),fun t => ?_⟩
    obtain ⟨_,_,⟨_,_,u,_,_,su,_⟩,_⟩ := h t.1
    obtain ⟨_,_,⟨_,_,v,_,_,sv,_⟩,_⟩ := k t.2
    refine ⟨c,0,(frame u v).map (A t).iso,rfl,fun j => Fin.elim0 j,?_,
      by intro j; exact (congrFun (map_zero c.eval) j.val).symm⟩
    change orient (sum (selfDatum (P t.1)) (selfDatum (Q t.2))) (frame u v) = 1
    rw [Result41.Blocks.sign,self_sign,self_sign,su,sv,one_mul]

open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma oneHaus (D : FiberTarget G r q K.K) : T2Space (OnePoint D.T) := by
  let := stage_compact G r q
  let := stage_haus G r q
  let : CompactSpace (Spaces.plus K.K) := inferInstanceAs (CompactSpace (K.K ⊕ PUnit))
  let : T2Space (Spaces.plus K.K) := inferInstanceAs (T2Space (K.K ⊕ PUnit))
  let : T2Space (Target G r q K.K) := (smashFacts (stage G r q) (Spaces.plus K.K)).2
  exact D.e.symm.isEmbedding.t2Space

structure Pairing (G : StructureGroup) (r q s p : ℕ) (K L : Labels) where
  map : C(Target G r q K.K × Target G s p L.K,Target G (r+s) (q+p) (pairLabels K L).K)
  left : ∀ z, map ((Target G r q K.K).point,z) = (Target G _ _ (pairLabels K L).K).point
  right : ∀ z, map (z,(Target G s p L.K).point) = (Target G _ _ (pairLabels K L).K).point
  read : ∀ {z t P Q v w x y}, Reads z P v x → Reads t Q w y →
    Reads (map (z,t)) (joined P Q).plane (Fin.append v w) (x,y)

/-- The appended vector is proper, so the finite pairing extends over both poles. -/
lemma pairing (a : Admissible G r q) (b : Admissible G s p) (K L : Labels) :
    Nonempty (Pairing G r q s p K L) := by
  obtain ⟨D⟩ := fiber_target a K.K
  obtain ⟨E⟩ := fiber_target b L.K
  obtain ⟨T⟩ := fiber_target (add_ok a b) (pairLabels K L).K
  let := D.haus
  let := E.haus
  let := T.haus
  let := oneHaus D
  let := oneHaus E
  let : LocallyCompactSpace D.T := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : LocallyCompactSpace E.T := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  choose P x h _ using D.fiber
  choose Q y k _ using E.fiber
  obtain ⟨F,hF⟩ := finitePair a b D E P Q x y h k
  obtain ⟨g,gb,gr⟩ := extend_at_pole T.e T.v T.proper.continuous _ T.point F F.continuous
    _ ((Fin.appendHomeomorph q p).isProperMap.comp (D.proper.prodMap E.proper)) (fun t => by
      obtain ⟨u,e,j,_⟩ := T.read (hF t)
      exact ⟨u,e,j⟩)
  obtain ⟨j,jl,jr,jf⟩ := pairCompact (id : D.T × E.T → D.T × E.T) isProperMap_id
  refine ⟨⟨⟨_,g.continuous.comp (j.continuous.comp
    (D.e.continuous.prodMap E.e.continuous))⟩,?_,?_,?_⟩⟩
  · intro z
    change g (j (D.e _,E.e z)) = _
    rw [D.point,jl,gb]
  · intro z
    change g (j (D.e z,E.e _)) = _
    rw [E.point,jr,gb]
  intro z t A B v w i l hz ht
  obtain ⟨u,eu,_⟩ := D.read hz
  obtain ⟨o,eo,_⟩ := E.read ht
  have hu := h u
  have ho := k o
  rw [D.e.symm_apply_eq.mpr eu.symm] at hu
  rw [E.e.symm_apply_eq.mpr eo.symm] at ho
  obtain ⟨rfl,rfl,rfl⟩ := reads_unique hu hz
  obtain ⟨rfl,rfl,rfl⟩ := reads_unique ho ht
  change Reads (g (j (D.e z,E.e t))) _ _ _
  rw [eu,eo,jf,gr]
  exact hF (u,o)

abbrev ProductMap (A : Stage G n X) (B : Stage G m Y) :=
  Map G (A.r+B.r) (A.q+B.q) (A.d+B.d) (pairLabels A.labels B.labels).K

lemma block_of_eq (A : Stage G n X) (B : Stage G m Y)
    (D : Pairing G A.r A.q B.r B.q A.labels B.labels) (w : ProductMap A B)
    (h : ∀ x y, w.f (pair (x,y)) = D.map (A.rep.f x,B.rep.f y)) :
    Block A B w := by
  intro x y
  dsimp only
  rw [show w.f ↑(Fin.append x y) = _ from h ↑x ↑y]
  constructor
  · rintro (hx|hy)
    · rw [hx,D.left]
    · rw [hy,D.right]
  intro j k a b c hc v u t z hv hu
  rw [ordered_plane hc]
  exact D.read hv hu

lemma block_eq (A : Stage G n X) (B : Stage G m Y)
    (D : Pairing G A.r A.q B.r B.q A.labels B.labels) (w : ProductMap A B)
    (h : Block A B w) (x : V A.d) (y : V B.d) :
    w.f ↑(Fin.append x y) = D.map (A.rep.f ↑x,B.rep.f ↑y) := by
  by_cases hx : A.rep.f ↑x = (Target G A.r A.q A.labels.K).point
  · rw [(h x y).1 (.inl hx),hx,D.left]
  by_cases hy : B.rep.f ↑y = (Target G B.r B.q B.labels.K).point
  · rw [(h x y).1 (.inr hy),hy,D.right]
  obtain ⟨P,v,t,hv⟩ := reads_exists A.ok _ hx
  obtain ⟨Q,u,z,hu⟩ := reads_exists B.ok _ hy
  exact Result44.same_reads ((h x y).2 _ _ (selfDatum P) (selfDatum Q) _
    (ordered_sum _ _) _ _ _ _ hv hu) (D.read hv hu)

/-- Descend the paired homotopy through the sphere quotient at every time. -/
lemma paired_path (D : Pairing G r q s p K L)
    {f f' : Map G r q d K.K} {g g' : Map G s p e L.K}
    (hf : f.f.HomotopicRel f'.f {∞}) (hg : g.f.HomotopicRel g'.f {∞}) :
    ∃ w w' : Map G (r+s) (q+p) (d+e) (pairLabels K L).K,
      (∀ x y, w.f (pair (x,y)) = D.map (f.f x,g.f y)) ∧
      (∀ x y, w'.f (pair (x,y)) = D.map (f'.f x,g'.f y)) ∧
      w.f.HomotopicRel w'.f {∞} := by
  obtain ⟨H⟩ := hf
  obtain ⟨J⟩ := hg
  let j : I × S d × S e → I × S (d+e) := Prod.map id pair
  have cj : Continuous j := continuous_id.prodMap pair_continuous
  have hj : IsQuotientMap j := cj.isClosedMap.isQuotientMap cj
    (Function.surjective_id.prodMap pair_quotient.surjective)
  let F := fun z : I × S d × S e => D.map (H (z.1,z.2.1),J (z.1,z.2.2))
  let B := Target G (r+s) (q+p) (pairLabels K L).K
  let W : I × S (d+e) → B := fun z => z.2.elim B.point
    (fun v => F (z.1,split (d := d) (l := e) v))
  have eq (t : I) (z : S d × S e) : W (t,pair z) = F (t,z) := by
    rcases z with ⟨x,y⟩
    cases x with
    | none =>
      change B.point = D.map (H (t,∞),J (t,y))
      rw [H.eq_fst t (mem_singleton _),f.based,D.left]
    | some x =>
      cases y with
      | none =>
        change B.point = D.map (H (t,↑x),J (t,∞))
        rw [J.eq_fst t (mem_singleton _),g.based,D.right]
      | some y =>
        exact congrArg (fun z : V d × V e => F (t,↑z.1,↑z.2))
          ((Fin.appendHomeomorph d e).symm_apply_apply (x,y))
  have c : Continuous W := by
    apply hj.continuous_iff.mpr
    rw [show W ∘ j = F from funext fun z => eq _ _]
    exact D.map.continuous.comp
      ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        (J.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
  let w (t : I) : Map G (r+s) (q+p) (d+e) (pairLabels K L).K :=
    ⟨⟨fun x => W (t,x),c.comp (continuous_const.prodMk continuous_id)⟩,rfl⟩
  refine ⟨w 0,w 1,?_,?_,⟨{
    toFun := W, continuous_toFun := c,
    map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl,
    prop' := by rintro t x rfl; rfl }⟩⟩
  · intro x y
    exact (eq 0 (x,y)).trans (by simp only [F,H.apply_zero,J.apply_zero])
  · intro x y
    exact (eq 1 (x,y)).trans (by simp only [F,H.apply_one,J.apply_one])

theorem smash_total : PTOperationsSpec.smash_total := by
  intro G _ n m X Y _ _ x y
  obtain ⟨A,ha,ea⟩ := evenStage x
  obtain ⟨B,hb,eb⟩ := evenStage y
  obtain ⟨D⟩ := pairing A.ok B.ok A.labels B.labels
  obtain ⟨w,_,hw,_⟩ := paired_path D (f := A.rep) (f' := A.rep)
    (g := B.rep) (g' := B.rep) (.refl _) (.refl _)
  have hd : A.d+B.d = n+m+(A.r+B.r) := by rw [A.size,B.size]; omega
  exact ⟨_,A,B,ha,hb,ea,eb,w,block_of_eq A B D w hw,hd,add_ok A.ok B.ok,rfl⟩

theorem smash_regular : PTOperationsSpec.smash_regular := by
  intro G _ n m X Y _ _ x y z h
  obtain ⟨A,B,ha,hb,ea,eb,p,hp,hd,c,ep⟩ := h
  obtain ⟨D⟩ := pairing A.ok B.ok A.labels B.labels
  obtain ⟨f,rf,hf⟩ := approx A.ok A.rep
  obtain ⟨g,rg,hg⟩ := approx B.ok B.rep
  obtain ⟨w,w',hw,hw',path⟩ := paired_path D (f := A.rep) (f' := f)
    (g := B.rep) (g' := g) hf hg
  have eq : w.f = p.f := by
    apply ContinuousMap.ext
    intro v
    cases v with
    | none => exact w.based.trans p.based.symm
    | some v =>
      obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendHomeomorph A.d B.d).surjective v
      exact (hw ↑i ↑j).trans (block_eq A B D p hp i j).symm
  rw [eq] at path
  let A' : Stage G n X := { A with rep := f }
  let B' : Stage G m Y := { B with rep := g }
  refine ⟨A',B',ha,hb,rf,rg,?_,?_,w',block_of_eq A' B' D w' hw',hd,c,?_⟩
  · exact Eq.trans (Quot.sound (Step.path hf.symm)) ea
  · exact Eq.trans (Quot.sound (Step.path hg.symm)) eb
  · exact Eq.trans (Quot.sound (Step.path path.symm)) ep

end IndexGeometry.TOP05.PTOperations
