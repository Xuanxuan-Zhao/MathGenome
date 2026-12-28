import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTorus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.PerfectTorus
open CategoryTheory HomologicalComplex P202.Homology.TorusHomology P202Specs.TorusHomology
  P202.Cellular P202Specs.CellularChains P202Specs.SingularChains P202Specs.RelativeSingularChains
  FiltrationRanks
universe u
variable (K : Type u) [Field K]

/-- Apply the coordinate retractions to cellular chains with coefficients
in K. Each retraction fixes its own cell, collapses the other cells in the
same degree, and misses every cell one degree higher. -/
private lemma betti (j : ℕ) : b K (TopCat.of (Circle × Circle)) j = Nat.choose 2 j := by
  let : CWStructure (Torus 2) := cubicalCWStructure 2
  obtain ⟨labels,h⟩ := cubicalCWStructure_isProduct 2
  have strata := fun n c => (h n c).1
  have charts : ∀ n (c : Cell (Torus 2) n), ∃ e : Disk n ≃ₜ Cube (labels n c).val,
      characteristic (Torus 2) n c = (cubeChart (labels n c).val).comp ⟨e,e.continuous⟩ := by
    intro n c
    obtain ⟨e,_,he⟩ := (h n c).2
    exact ⟨e,he⟩
  have dz (n : ℕ) : differential (Torus 2) K K n = 0 := by
    apply differential_eq_zero_of_cell_retractions _ _ _ n (fun c =>
      ⟨coordinateReset (labels n c).val,coordinateReset_preserves_skeletonLT labels strata _⟩)
    · intro c
      apply cellularDegreeMap_eq_zero_of_range_subset
      intro z
      simpa only [(labels n c).property] using
        coordinateReset_range_skeletonLT labels strata (labels n c).val (x := z) (Set.mem_univ _)
    · intro c
      apply PairMap.ext
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      exact Subtype.ext (congrArg (fun g : C(Disk n,Torus 2) => g z.down)
        (coordinateReset_characteristic_eq labels charts n c))
    · exact fun c d ne z => coordinateReset_other_characteristic_lands labels charts strata
        n c d ne (x := z.down) (Set.mem_univ _)
  have zeroD (i l : ℕ) : (cellularComplex (Torus 2) K K).d i l = 0 := by
    by_cases eq : i = l+1
    · subst i
      simpa only [cellularComplex,ChainComplex.of_d] using dz l
    exact ChainComplex.of_d_ne _ _ eq
  obtain ⟨e⟩ := P202.Homology.cellularCellGroups (Torus 2) K K j
  let t : (Circle × Circle) ≃ₜ Torus 2 := Homeomorph.finTwoArrow.symm
  let a := ((HomologicalComplex.homologyFunctor _ _ (j : ℤ)).mapIso
    ((ordinaryFunctor K K).mapIso (TopCat.isoOfHomeo t : TopCat.of (Circle × Circle) ≅ TopCat.of (Torus 2)))).toLinearEquiv
  let E := a.trans ((P202.Homology.CellularComparison.comparisonIso (Torus 2) K K j).symm.toLinearEquiv.trans
    ((homologyEquivOfZero _ zeroD j).trans (e.trans
      ((Finsupp.mapDomain.linearEquiv K K (labels j)).trans
        (Finsupp.linearEquivFunOnFinite K K (ActiveSet 2 j))))))
  exact E.finrank_eq.trans (by simp)
end JointTopology.PerfectTorus
end

noncomputable section
namespace JointTopology.PerfectTorus
open SmoothManifolds MorseData DTorus Real Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 800000

private abbrev coord := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
private abbrev model : Plane ≃ₜ ModelData.ModelSpace 2 .euclidean :=
  coord.symm.toHomeomorph.trans (Homeomorph.Set.univ E).symm
private abbrev branch (c : OpenPartialHomeomorph T Plane) :=
  c.trans model.toOpenPartialHomeomorph

/-- Convert the flat inverse branches to Euclidean model charts and
extend the resulting smooth atlas to a maximal one. -/
private lemma surface : ∃ S : Srf, Angular S := by
  have flat := DTorus.identification.2.2.2.1
  let A : Set (ModelData.ModelChart 2 .euclidean T) :=
    {e | ∃ c : OpenPartialHomeomorph T Plane, ⇑c.symm = square Circle.exp ∧ e = branch c}
  have cover : AtlasData.IsAtlas A := by
    intro p
    obtain ⟨c,hc,hp⟩ := flat.chart p
    exact ⟨branch c,⟨c,hc,rfl⟩,hp,mem_univ _⟩
  have trans (c d : OpenPartialHomeomorph T Plane)
      (hc : ⇑c.symm = square Circle.exp) (hd : ⇑d.symm = square Circle.exp) :
      let e := (branch c).symm.trans (branch d)
      AtlasData.ContDiffOnModel ⊤ e e.source := by
    let e := c.symm.trans d
    intro _ x hx
    refine ⟨coord ⁻¹' e.source, e.open_source.preimage coord.continuous,
      ⟨hx.1.2,hx.2.1⟩, coord.symm ∘ (d ∘ id ∘ c.symm) ∘ coord, ?_,fun _ _ _ => rfl⟩
    intro y hy
    have hs := (flat.2.2.2 c d hc hd _ (c.map_target hy.1) hy.2).1
    rw [c.right_inv hy.1] at hs
    exact (coord.symm.contDiff.contDiffAt.comp y (hs.comp y coord.contDiff.contDiffAt)).contDiffWithinAt
  have atlas : AtlasData.IsContDiffAtlas ⊤ A := by
    refine ⟨cover,?_⟩
    rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
    exact ⟨trans c d hc hd, trans d c hd hc⟩
  refine ⟨⟨⟨inferInstance,inferInstance,A,cover⟩,⟨_,maximalExtension_isMaximal atlas⟩⟩,?_⟩
  intro p
  obtain ⟨c,hc,hp⟩ := flat.chart p
  refine ⟨branch c,subset_maximalExtension atlas ⟨c,hc,rfl⟩,⟨hp,mem_univ _⟩,?_⟩
  intro q hq
  change square Circle.exp (coord (coord.symm (c q))) = q
  rw [coord.apply_symm_apply,← hc,c.left_inv hq.1]

private def g (η : ℝ) (v : E) := cos (v 0) + η * cos (v 1)
private abbrev pr (i : Fin 2) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma grad (η : ℝ) : fderiv ℝ (g η) = fun z =>
    -sin (z 0) • pr 0 + η • (-sin (z 1) • pr 1) := by
  funext z
  exact ((pr 0).hasFDerivAt.cos.add ((pr 1).hasFDerivAt.cos.const_smul η)).fderiv

private lemma hess (η : ℝ) (z v w : E) : chartHessian (g η) z v w =
    -cos (z 0) * v 0 * w 0 + η * (-cos (z 1) * v 1 * w 1) := by
  unfold chartHessian
  rw [grad]
  have h := ((pr 0).hasFDerivAt (x := z)).sin.neg.smul_const (pr 0)
  have k := ((pr 1).hasFDerivAt (x := z)).sin.neg.smul_const (pr 1)
  erw [(h.add (k.const_smul η)).fderiv]
  simp [pr]

private lemma axis (x : ℝ) : sin x = 0 ↔ Circle.exp x = 1 ∨ Circle.exp x = -1 := by
  have im := Complex.exp_ofReal_mul_I_im x
  change (Circle.exp x).val.im = _ at im
  constructor
  · intro h
    have s := sin_sq_add_cos_sq x
    rw [h] at s
    rcases (sq_eq_one_iff.mp (show cos x ^ 2 = 1 by linarith)) with e|e
    · left; apply Subtype.ext; apply Complex.ext <;> simp [h,e]
    · right; apply Subtype.ext; apply Complex.ext <;> simp [h,e]
  · rintro (h|h) <;> rw [← im,h] <;> simp

private lemma stationary (η : ℝ) (hη : 0 < η) (z : E) :
    fderiv ℝ (g η) z = 0 ↔ sin (z 0) = 0 ∧ sin (z 1) = 0 := by
  rw [grad]
  constructor
  · intro h
    have a := DFunLike.congr_fun h (![1,0] : E)
    have b := DFunLike.congr_fun h (![0,1] : E)
    simp [pr,hη.ne'] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    simp [a,b]

private lemma regularHess (η : ℝ) (hη : 0 < η) (z : E)
    (hz : fderiv ℝ (g η) z = 0) : IsNonsingular (chartHessian (g η) z) := by
  obtain ⟨a,b⟩ := (stationary η hη z).mp hz
  have ca : cos (z 0) ≠ 0 := by intro h; simpa [h,a] using sin_sq_add_cos_sq (z 0)
  have cb : cos (z 1) ≠ 0 := by intro h; simpa [h,b] using sin_sq_add_cos_sq (z 1)
  intro v hv
  have x := hv ![1,0]
  have y := hv ![0,1]
  simp [hess,ca,cb,hη.ne'] at x y
  funext i
  fin_cases i
  · exact x
  · exact y

private def poles : Set T := {(1,1),(1,-1),(-1,1),(-1,-1)}

private lemma morseAndCritical {S : Srf} (a : Angular S) {η : ℝ} (hη : 0 < η) :
    IsMorse S (height η) ∧ {p | IsCritical S (height η) p} = poles := by
  have localG (p : T) : ∃ c, IsChartExtension S (height η) p c (g η) ∧
      angle (c p).val = p := by
    obtain ⟨c,hc,hp,e⟩ := a p
    refine ⟨c,⟨hc,hp,univ,isOpen_univ,mem_univ _,?_,?_⟩,e p hp⟩
    · apply ContDiff.contDiffOn
      unfold g
      fun_prop
    · filter_upwards [c.open_source.mem_nhds hp] with q hq
      exact (show g η (c q).val = height η (angle (c q).val) by
        simp [g,height,angle]).trans (congrArg (height η) (e q hq))
  have crit (p : T) (c) (hc : IsChartExtension S (height η) p c (g η)) :
      IsCritical S (height η) p ↔ fderiv ℝ (g η) (c p).val = 0 := by
    refine ⟨?_, fun h => ⟨c,g η,hc,h⟩⟩
    rintro ⟨d,f,h⟩
    exact (Hessian.change S _ p c d _ _ h hc).1.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p
    obtain ⟨c,⟨hc,hp,U,o,u,s,e⟩,_⟩ := localG p
    exact scalarContDiffAt_of_chart S.smoothStructure.property.1 hc hp ⟨U,o,u,_,s,e⟩
  · intro p hp
    obtain ⟨c,hc,_⟩ := localG p
    have hz := (crit p c hc).mp hp
    exact ⟨c,g η,_,⟨⟨hc,hz⟩,rfl⟩,regularHess η hη _ hz⟩
  · ext p
    obtain ⟨c,hc,e⟩ := localG p
    rw [mem_ofPred,crit p c hc,stationary η hη,axis,axis]
    conv_rhs => rw [← e]
    simp only [angle,poles,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
    tauto

private lemma separated {η : ℝ} (hη : 0 < η) (h1 : η < 1) :
    InjOn (height η) poles := by
  intro p hp q hq he
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;>
    first | rfl | (simp [height] at he; exfalso; linarith)

open HandleData MorseInequalities FiltrationRanks MorseFilter
private lemma lengthOf {L : List T} {A : Set T} (nd : L.Nodup)
    (mem : ∀ p, p ∈ L ↔ p ∈ A) : L.length = A.ncard := by
  classical
  have e : (↑L.toFinset : Set T) = A := by ext p; simp [mem]
  rw [← e,ncard_coe_finset,List.toFinset_card_of_nodup nd]

private lemma four : poles.ncard = 4 := by
  have ne : (1 : Circle) ≠ -1 := by
    intro h
    have e := congrArg (fun z : Circle => z.val.re) h
    norm_num at e
  unfold poles
  rw [ncard_insert_of_notMem,ncard_insert_of_notMem,ncard_insert_of_notMem,ncard_singleton]
    <;> simp [ne,Ne.symm ne]

variable {S : Srf} {f : T → ℝ} {L : List (T × ℕ)} {l r : ℝ}

private lemma matchCount (st : Steps S f (fun _ => 1) r l L)
    (nd : (L.map Prod.fst).Nodup) (mem : ∀ p, p ∈ L.map Prod.fst ↔ IsCritical S f p)
    (j : ℕ) : (L.map Prod.snd).count j = criticalCount S f j := by
  classical
  let test := fun p => decide (HasIndex S f p j)
  have eq : (L.map Prod.snd).count j = ((L.map Prod.fst).filter test).length := by
    clear nd mem
    induction st with
    | finish => simp
    | @next l p i d tail _ _ _ _ _ _ _ _ hi _ _ ih =>
      have iff : test p = true ↔ i = j := by
        simp only [test,decide_eq_true_eq]
        refine ⟨?_,fun e => e ▸ hi⟩
        rintro ⟨c,g,_,⟨hc,rfl⟩,rfl⟩
        obtain ⟨d,h,_,⟨hd,rfl⟩,rfl⟩ := hi
        exact (Hessian.change S f p d c h g hc hd.1).2.2.1
      simp [List.count_cons,List.filter_cons,iff,ih]
      split <;> simp_all
  rw [eq]
  apply lengthOf (A := {p | HasIndex S f p j}) (nd.filter test)
  intro p
  simp only [List.mem_filter,mem,test,decide_eq_true_eq,mem_ofPred_eq,and_iff_right_iff_imp]
  rintro ⟨c,g,H,h,_⟩
  exact ⟨c,g,h.1⟩

private lemma capacity (L : List ℕ) (j : ℕ) (hj : 2 < j) :
    L.count 0 + L.count 1 + L.count 2 + L.count j ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons]
    split_ifs <;> omega

private lemma perfect (L : List ℕ) (h : L.length = 4)
    (lo : ∀ j, Nat.choose 2 j ≤ L.count j) :
    ∀ j, L.count j = Nat.choose 2 j := by
  have a := lo 0
  have b := lo 1
  have c := lo 2
  change 1 ≤ L.count 0 at a
  change 2 ≤ L.count 1 at b
  change 1 ≤ L.count 2 at c
  intro j
  have bound := capacity L 3 (by decide)
  by_cases hj : 2 < j
  · rw [Nat.choose_eq_zero_of_lt hj]
    have := capacity L j hj
    omega
  interval_cases j <;> norm_num <;> omega

open SmoothHandle
private abbrev startMap (B : Body.{0} 2) : ULift.{0} Empty → B.X :=
  fun x => x.down.elim
private def built (B D : Body.{0} 2) (ks : List ℕ) :=
  Nonempty (Presentation ∅ B (startMap B) ks D (startMap D))

private lemma move {B D Y : Body.{0} 2} {ks : List ℕ} (h : built B D ks)
    (F : D.X → Y.X) (hf : IsDiffeomorphism D.smooth Y.smooth F) : built B Y ks := by
  obtain ⟨pr⟩ := h
  have e : F ∘ startMap D = startMap Y := funext fun x => x.down.elim
  exact ⟨e ▸ Presentation.rename pr F hf⟩

private lemma grow {B D Y : Body.{0} 2} {ks : List ℕ} (h : built B D ks)
    {k q : ℕ} {a : Wall k q → D.X} (step : Attachment D Y a) : built B Y (ks ++ [k]) := by
  obtain ⟨pr⟩ := h
  have e : step.old ∘ startMap D = startMap Y := funext fun x => x.down.elim
  exact ⟨e ▸ Presentation.attach pr step (by simp) (by simp)⟩

/-- Keep the list of indices during the handle construction. Shrinking
the isolated critical interval leaves regular pieces on both sides. -/
private lemma record (hm : IsMorse S f)
    (st : Steps S f (fun _ => 1) r l L)
    (E : Domain S (sublevel f r)) {t : ℝ} (D : Domain S (sublevel f t))
    {B : Body.{0} 2} {ks : List ℕ} (old : built B D.body ks)
    (tl : t ≤ l) (gap : ∀ x ∈ slab f t l, ¬ IsCritical S f x)
    (transport : ∀ {a b : ℝ} (U : Domain S (sublevel f a)) (V : Domain S (sublevel f b))
      {is : List ℕ}, built B U.body is → a < b →
      (∀ x ∈ slab f a b, ¬ IsCritical S f x) → built B V.body is) :
    built B E.body (ks ++ L.map Prod.snd) := by
  have compact (a b : ℝ) : IsCompact (slab f a b) :=
    (isClosed_Icc.preimage (HandleBlock.scalarCont hm.1)).isCompact
  induction st generalizing t ks with
  | @finish l lt _ _ free =>
    simp only [List.map_nil,List.append_nil]
    apply transport D E old (tl.trans_lt lt)
    intro x hx
    exact (le_total (f x) l).elim (fun h => gap x ⟨hx.1,h⟩) (fun h => free x ⟨h,hx.2⟩)
  | @next l p k d tail pos _ left _ _ _ free crit idx only _ ih =>
    obtain ⟨q,_,model,ev⟩ := CriticalChange.handle S f p d hm.1 (hm.2 p crit) idx pos
      (compact _ _) (fun x hx => ⟨by simp,only x hx⟩)
    obtain ⟨ε,ep,ed,_,_,_,_,cut,stages,H,F,hF,_⟩ := ev.exists
    have lower : built B stages.A.body ks := by
      apply transport D stages.A old (by linarith)
      intro x hx h
      have a : t ≤ f x := hx.1
      have b : f x ≤ f p - ε := hx.2
      by_cases u : f x ≤ l
      · exact gap x ⟨a,u⟩ h
      by_cases v : f x ≤ f p - d
      · exact free x ⟨le_of_not_ge u,v⟩ h
      have eq := only x ⟨le_of_not_ge v,by linarith⟩ h
      rw [eq] at b
      linarith
    have upper := move (grow lower H.step) F hF
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    apply ih stages.T upper (by linarith)
    intro x hx h
    have a := hx.1
    rw [only x ⟨by linarith,hx.2⟩ h] at a
    linarith


private lemma realize (hm : IsMorse S f) (hb : boundary S = ∅)
    (st : Steps S f (fun _ => 1) r l L) (lo : sublevel f l = ∅) (hi : sublevel f r = univ) :
    closedPresentation (closedT S hb) (L.map Prod.snd) := by
  obtain ⟨D⟩ : Nonempty (Domain S (sublevel f l)) := by
    rw [lo]
    exact Domains.domain (by simp) (by simp)
  let E : Domain S (sublevel f r) :=
    ⟨(closedT S hb).toBody,id,IsEmbedding.id,by change range (@id T) = _; rw [range_id,hi],
      fun _ _ _ _ _ _ => Iff.rfl,by change id '' boundary S = _; rw [hi]; simp⟩
  have empty (x : D.body.X) : False := by
    have e : D.i x ∈ range D.i := ⟨x,rfl⟩
    exact (D.image.trans lo).subset e
  have free (x) (hx : x ∈ slab f l l) : ¬IsCritical S f x := by
    have a : x ∈ sublevel f l := hx.2
    rw [lo] at a
    exact a.elim
  have init : built D.body D.body [] := ⟨.start _ _⟩
  refine ⟨D.body,⟨empty⟩,record hm st E D init le_rfl free ?_⟩
  intro a b U V ks old ab reg
  obtain ⟨h,_,smooth⟩ := (RegularSlab.interior S f a b (by simp) ab hm.1
    (isClosed_Icc.preimage (HandleBlock.scalarCont hm.1)).isCompact reg).2 (by simp)
    univ isOpen_univ (subset_univ _)
  obtain ⟨F,hF,_⟩ := Decomposition.renameStage U V h smooth
  exact move old F hF


universe u

/-- TOP02-3.12. The four critical points saturate the three weak Morse
inequalities. The presentation records their indices without any perturbation. -/
theorem perfectMorse : result.{u} := by
  obtain ⟨S,a⟩ := surface
  have hb : boundary S = ∅ := intrinsicBoundary_euclidean S
  refine ⟨S,hb,a,?_⟩
  intro η hη h1
  obtain ⟨hm,crit⟩ := morseAndCritical a hη
  have sep : Separated S (height η) := by
    unfold Separated
    rw [crit]
    exact ⟨by simp [poles],separated hη h1⟩
  obtain ⟨l,r,lo,hi,_,fil⟩ := closedFiltration (closedT S hb) (height η) hm sep
  change Filtration S (height η) l r at fil
  obtain ⟨L,nd,mem,st⟩ := fil.2.2 (fun _ => 1) (fun _ _ => one_pos)
  have cnt := matchCount st nd mem
  have len : (L.map Prod.snd).length = 4 := by
    have eq := lengthOf (A := poles) nd (fun p => (mem p).trans (show
      p ∈ {x | IsCritical S (height η) x} ↔ p ∈ poles by rw [crit]))
    simpa [four] using eq
  have lower := (inequalities ℚ S (height η) hb hm).2.2.1
  have exactCount : ∀ j, (L.map Prod.snd).count j = Nat.choose 2 j := by
    apply perfect _ len
    intro j
    rw [cnt,← betti ℚ]
    exact lower j
  have m (j) := (cnt j).symm.trans (exactCount j)
  refine ⟨fun z => by simp [height,angle],hm,sep,crit,m 0,m 1,m 2,
    fun K _ j => (m j).trans (betti K j).symm,l,r,L,lo,hi,st,nd,mem,
    realize hm hb st lo hi,cnt,?_⟩
  norm_num [eulerSum,Finset.sum_range_succ,exactCount]

end JointTopology.PerfectTorus
end
