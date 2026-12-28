import Mathlib.SetTheory.Ordinal.Rank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_5
import Batteries.Tactic.OpenPrivate

noncomputable section
open P202.Cellular P202Specs.Topology Set Metric Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HAttConn
open HRel.Spec C1_4.Spec

theorem comparison_of (conn : Spec.connectivity.{u}) : Spec.comparison.{u} := by
  intro X _ A d hd h
  obtain ⟨meet,van⟩ := conn hd h
  have sur : Function.Surjective (componentMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X))) := by
    intro z
    obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective z
    obtain ⟨x,hx⟩ := meet z
    exact ⟨ZerothHomotopy.mk x, ZerothHomotopy.sound hx.symm.somePath⟩
  refine ⟨sur, fun h₂ => ⟨?_,sur⟩, ?_⟩
  · intro a b e
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨r,rfl⟩ := ((HPairLow.tail X A x).2.1 a).mpr e
    rw [(van 0 (by omega) x).elim r (constantClass 0 A x)]
    rfl
  intro x n
  have pos (hn : n + 1 < d) : Function.Surjective (higherInduced n (incl x)) :=
    fun a => ((C1_4.exactGroups X A x n).2.1 _ C1_2.incFormula a).mpr
      ((van n (by omega) x).elim _ _)
  refine ⟨pos, fun hn => ⟨?_,pos (by omega)⟩⟩
  intro a b e
  apply div_eq_one.mp
  obtain ⟨r,hr⟩ := (C1_4.atSubspace (x := x) (a / b)).mpr (by rw [map_div,e,div_self'])
  obtain ⟨s,hs⟩ := (C1_4.atSubspace (x := x) (n := n) 1).mpr (map_one _)
  rw [← hr, (van (n+1) (by omega) x).elim r s, hs]

open P202.Topology CellApprox AbstractSimplicialComplex

private def full (n : ℕ) : AbstractSimplicialComplex (Option (Fin n)) where
  simplices := {s | s.Nonempty}
  nonempty _ h := h
  face _ _ h := h

-- Embed the cube by scaled weights, using the extra vertex for the remaining mass.
private theorem retractCube (n : ℕ) :
    ∃ (i : C(UnitCube n,(full n).Realization)) (r : C((full n).Realization,UnitCube n)),
      ∀ x, r (i x) = x := by
  let b : ℝ := n + 1
  have hb : 0 < b := by unfold b; positivity
  let w (x : UnitCube n) : Option (Fin n) → ℝ
    | none => 1 - ∑ j, (x j : ℝ) / b
    | some j => (x j : ℝ) / b
  have pos (x : UnitCube n) : 0 ≤ Finsupp.equivFunOnFinite.symm (w x) := by
    intro j
    change 0 ≤ w x j
    cases j with
    | some j => exact div_nonneg (x j).property.1 hb.le
    | none =>
      apply sub_nonneg.mpr
      rw [← Finset.sum_div, div_le_iff₀ hb, one_mul]
      calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (x j).property.2
        _ ≤ b := by simp [b]
  let a (x : UnitCube n) : Convexity.StdSimplex ℝ (Option (Fin n)) :=
    ⟨Finsupp.equivFunOnFinite.symm (w x),pos x,by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ j, w x j = 1
      rw [Fintype.sum_option]
      simp [w]⟩
  let i (x : UnitCube n) : (full n).Realization :=
    ⟨a x, Convexity.StdSimplex.support_weights_nonempty _⟩
  have hi : Continuous i := by
    apply (finiteRealization_coordinateEmbedding _ (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous (fun x => w x j)
    cases j <;> simp only [w] <;> fun_prop
  let r (z : (full n).Realization) : UnitCube n :=
    fun j => Set.projIcc 0 1 zero_le_one (z.val.weights (some j) * b)
  have hr : Continuous r := continuous_pi fun j =>
    continuous_projIcc.comp ((continuous_realization_weight _ (some j)).mul continuous_const)
  refine ⟨⟨i,hi⟩,⟨r,hr⟩,fun x => funext fun j => ?_⟩
  change Set.projIcc 0 1 zero_le_one (((x j : ℝ) / b) * b) = x j
  rw [div_mul_cancel₀ _ hb.ne', Set.projIcc_of_mem zero_le_one (x j).property]

private theorem miss {V : Type u} [TopologicalSpace V] {n : ℕ}
    (D : Chart V) (hn : n < D.k) (f : C(UnitCube n,V)) :
    ∃ (H : I × UnitCube n → V) (y : Coord D.k), Continuous H ∧
      (∀ x, H (0,x) = f x) ∧ (∀ t x, f x ∉ D.e.source → H (t,x) = f x) ∧
      y ∈ ball D.c D.r ∧ ∀ x, H (1,x) ≠ D.e.symm y := by
  obtain ⟨i,r,hi⟩ := retractCube n
  obtain ⟨H,m,hH,h₀,hfix,_,_,⟨e,he⟩,dim,pieces⟩ :=
    approximation (full n) (Set.toFinite _) (fun _ : Unit => D)
      (fun _ _ h => False.elim (h (Subsingleton.elim _ _))) _ (f.continuous.comp r.continuous)
  obtain ⟨S,a,_,cov,_,dense⟩ := pieces ()
  obtain ⟨y,reg,hy⟩ := dense.exists_mem_open (U := ball D.c D.r) isOpen_ball (nonempty_ball.mpr D.pos)
  refine ⟨fun p => H (p.1,i p.2),y,hH.comp (continuous_fst.prodMk
    (i.continuous.comp continuous_snd)),fun x => (h₀ _).trans (congrArg f (hi x)),
    fun t x hx => (hfix t (i x) (fun _ => by simpa [hi] using hx)).trans
      (congrArg f (hi x)),hy,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := e.surjective (i x)
  rw [he] at hz
  change H (1,i x) = D.e.symm y at hx
  rw [← hz] at hx
  obtain ⟨s,hs,p,rfl⟩ := cov z ⟨y,hy,hx.symm⟩
  have hmem : (HMesh.slice (a s) y).Nonempty := by
    rw [← reg.2 hy s hs]
    exact ⟨_,p,hx,rfl⟩
  obtain ⟨w,hw⟩ := hmem
  have rank := (reg.1 s ⟨w,hw.2⟩).2.1
  have bound := dim (n+1) (fun s => by simpa using Finset.card_le_univ s.val) s
  simp only [Coord,finrank_euclideanSpace_fin] at rank
  omega

end JointTopology.Homotopy.HAttConn
namespace JointTopology.StagedAttachment
open private casesDisk StagedAttachment.partMem StagedAttachment.chartIn from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
open CellApprox
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
  {S : Set R.Label} {c : R.Label}

private theorem boundaryRest (hs : R.stable S) (hc : c ∈ S) (_ht : R.stable (S \ {c}))
    (z : Sphere (R.dim c)) : R.chart c (boundaryInclusion _ z) ∈ R.part (S \ {c}) := by
  rcases hs c hc z with h|h
  · exact .inl h
  obtain ⟨b,hb,k⟩ := mem_iUnion₂.mp h
  exact (StagedAttachment.partMem R k).mpr ⟨hb, fun e => by
    have rel := R.earlier k (R.boundary c z)
    change b = c at e
    subst b
    exact (lt_irrefl _) (Acc.rank_lt_of_rel (R.wf.apply c) rel)⟩

private theorem apart {x : X} (h : x ∈ R.part (S \ {c})) : x ∉ R.cell c :=
  fun k => ((StagedAttachment.partMem R k).mp h).2 rfl

private theorem testOpen (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c}))
    (U : Set X) (ho : IsOpen ((Subtype.val : R.part (S \ {c}) → X) ⁻¹' U))
    (hd : IsOpen (R.chart c ⁻¹' U)) :
    IsOpen ((Subtype.val : R.part S → X) ⁻¹' U) := by
  let F := R.part S ∩ Uᶜ
  have sub (x : R.part S) : x.val ∈ R.part S := x.property
  have aux {Y : Type u} [TopologicalSpace Y] (g : Y → X)
      (hg : ∀ y, g y ∈ R.part S) (hu : IsOpen (g ⁻¹' U)) : IsClosed (g ⁻¹' F) := by
    simpa [F,preimage_inter,preimage_compl,show g ⁻¹' R.part S = univ from
      eq_univ_of_forall hg] using hu.isClosed_compl
  have e : (Subtype.val : R.part S → X) ⁻¹' F =
      ((Subtype.val : R.part S → X) ⁻¹' U)ᶜ := by ext x; exact and_iff_right x.property
  apply isClosed_compl_iff.mp
  rw [← e]
  apply (closedTest R S hs F inter_subset_left).mpr
  constructor
  · exact aux _ (fun x => Or.inl x.property)
      (ho.preimage (show Continuous (fun x : A => (⟨x.val,Or.inl x.property⟩ : R.part (S \ {c}))) from
        continuous_subtype_val.subtype_mk _))
  intro b hb
  by_cases h : b = c
  · subst b
    have ee : R.chart c ⁻¹' F = (R.chart c ⁻¹' U)ᶜ := by
      ext z; exact and_iff_right (StagedAttachment.chartIn R hs hc z)
    rw [ee]; exact hd.isClosed_compl
  have ew : R.chart b ⁻¹' F = (R.chart b ⁻¹' U)ᶜ := by
    ext z; exact and_iff_right (StagedAttachment.chartIn R hs hb z)
  rw [ew]
  exact (ho.preimage (show Continuous (fun z => (⟨R.chart b z,
    StagedAttachment.chartIn R ht (show b ∈ S \ {c} from ⟨hb,h⟩) z⟩ : R.part (S \ {c}))) from
    (R.chart b).continuous.subtype_mk _)).isClosed_compl

private def coord (c : R.Label) (x : X) : Coord (R.dim c) :=
  letI : Nonempty (OpenDisk (R.dim c)) := ⟨⟨0,mem_ball_self one_pos⟩⟩
  (Function.invFun (R.chart c ∘ interiorInclusion (R.dim c)) x).val

private theorem readCoord (c : R.Label) (z : OpenDisk (R.dim c)) :
    R.coord c (R.chart c (interiorInclusion _ z)) = z.val := by
  have inj : Function.Injective (R.chart c ∘ interiorInclusion (R.dim c)) :=
    R.inj c
  exact congrArg Subtype.val (Function.leftInverse_invFun inj z)

private theorem diskCell (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c}))
    (z : Disk (R.dim c)) : R.chart c z ∈ R.cell c ↔ z.val ∈ OpenDisk (R.dim c) := by
  constructor
  · intro hz
    rcases casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact w.property
    exact False.elim (R.apart (R.boundaryRest hs hc ht w) hz)
  · intro hz
    exact ⟨⟨z.val,hz⟩,rfl⟩

private def localChart (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c})) :
    OpenPartialHomeomorph (R.part S) (Coord (R.dim c)) := by
  classical
  let g (y : Coord (R.dim c)) : R.part S :=
    if h : y ∈ OpenDisk (R.dim c) then ⟨_,StagedAttachment.chartIn R hs hc
      (interiorInclusion _ ⟨y,h⟩)⟩ else ⟨_,StagedAttachment.chartIn R hs hc ⟨0,mem_closedBall_self zero_le_one⟩⟩
  have eg (y : OpenDisk (R.dim c)) :
      (g y.val).val = R.chart c (interiorInclusion _ y) := by
    unfold g
    rw [dite_eq_left y.property]
  refine {
    toFun := fun x => R.coord c x.val
    invFun := g
    source := Subtype.val ⁻¹' R.cell c
    target := OpenDisk (R.dim c)
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := by
      apply R.testOpen hs hc ht
      · rw [eq_empty_of_forall_notMem (s := (Subtype.val : R.part (S \ {c}) → X) ⁻¹' R.cell c)
          (fun x => R.apart x.property)]
        exact isOpen_empty
      · rw [show R.chart c ⁻¹' R.cell c = (Subtype.val : Disk (R.dim c) → _) ⁻¹' OpenDisk (R.dim c) from
          Set.ext (R.diskCell hs hc ht)]
        exact isOpen_ball.preimage continuous_subtype_val
    open_target := isOpen_ball
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }
  · rintro ⟨x,h⟩ ⟨z,rfl⟩
    change R.coord c (R.chart c (interiorInclusion _ z)) ∈ OpenDisk (R.dim c)
    rw [R.readCoord]
    exact z.property
  · intro y hy
    exact ⟨⟨y,hy⟩,(eg ⟨y,hy⟩).symm⟩
  · rintro ⟨x,h⟩ ⟨z,rfl⟩
    apply Subtype.ext
    change (g (R.coord c (R.chart c (interiorInclusion _ z)))).val = _
    rw [R.readCoord,eg]; rfl
  · intro y hy
    rw [eg ⟨y,hy⟩,R.readCoord]
  · apply _root_.continuousOn_iff'.mpr
    intro U hu
    let W := R.cell c ∩ R.coord c ⁻¹' U
    refine ⟨Subtype.val ⁻¹' W,R.testOpen hs hc ht W ?_ ?_,?_⟩
    · rw [show (Subtype.val : R.part (S \ {c}) → X) ⁻¹' W = ∅ from
        eq_empty_of_forall_notMem fun x h => R.apart x.property h.1]
      exact isOpen_empty
    · have eq : R.chart c ⁻¹' W =
          (Subtype.val : Disk (R.dim c) → _) ⁻¹' (OpenDisk (R.dim c) ∩ U) := by
        ext z
        change R.chart c z ∈ R.cell c ∧ R.coord c (R.chart c z) ∈ U ↔
          z.val ∈ OpenDisk (R.dim c) ∧ z.val ∈ U
        rw [R.diskCell hs hc ht]
        exact and_congr_right fun h => by
          rw [show R.coord c (R.chart c z) = z.val from R.readCoord c ⟨z.val,h⟩]
      rw [eq]
      exact (isOpen_ball.inter hu).preimage continuous_subtype_val
    · ext x
      exact ⟨fun h => ⟨⟨h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact ((R.chart c).continuous.comp
      (show Continuous (interiorInclusion (R.dim c)) from continuous_subtype_val.subtype_mk _)).congr
      (fun y => (eg y).symm)

private theorem localChart_apply (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c}))
    (y : OpenDisk (R.dim c)) :
    ((R.localChart hs hc ht).symm y.val).val = R.chart c (interiorInclusion _ y) := by
  classical
  change (if h : y.val ∈ OpenDisk (R.dim c) then (⟨_,StagedAttachment.chartIn R hs hc
      (interiorInclusion _ ⟨y.val,h⟩)⟩ : R.part S) else
      ⟨_,StagedAttachment.chartIn R hs hc ⟨0,mem_closedBall_self zero_le_one⟩⟩).val = _
  rw [dite_eq_left y.property]

private theorem ballClosed (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c}))
    (r : ℝ) (hr : r < 1) :
    IsClosed ((R.localChart hs hc ht).symm '' closedBall 0 r) := by
  have sub : closedBall (0 : Coord (R.dim c)) r ⊆ OpenDisk (R.dim c) := closedBall_subset_ball hr
  convert (R.closed_chart_ball c 0 r sub).preimage
    (continuous_subtype_val (p := fun x => x ∈ R.part S)) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨interiorInclusion _ ⟨y,sub hy⟩,hy,(R.localChart_apply hs hc ht ⟨y,sub hy⟩).symm⟩
  · rintro ⟨z,hz,e⟩
    exact ⟨z.val,hz,Subtype.ext ((R.localChart_apply hs hc ht ⟨z.val,sub hz⟩).trans e)⟩

private def patch (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c})) :
    Chart (R.part S) where
  k := (R.dim c)
  e := R.localChart hs hc ht
  c := 0
  r := 1/4
  b := 1/2
  R := 3/4
  pos := by norm_num
  rb := by norm_num
  bR := by norm_num
  inside := closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1)
  small := R.ballClosed hs hc ht _ (by norm_num)
  middle := R.ballClosed hs hc ht _ (by norm_num)
  large := R.ballClosed hs hc ht _ (by norm_num)

-- Normalize a translated vector, tapering the translation to zero on the sphere.
-- Any zero has norm at most ‖y‖, where the translation is still exactly y.
private theorem radial {k : ℕ} (y : Coord k) (hy : y ∈ ball 0 (1/4)) :
    ∃ H : Disk k → C(I,Disk k),
      ContinuousOn H {z | z.val ≠ y} ∧
      (∀ z, H z 0 = z) ∧
      (∀ z : Sphere k, ∀ t, H (boundaryInclusion _ z) t = boundaryInclusion _ z) ∧
      ∀ z, z.val ≠ y → (H z 1).val ∈ Sphere k := by
  let a (z : Disk k) := min 1 (2 * (1 - ‖z.val‖))
  let w (z : Disk k) := z.val - a z • y
  have hw : Continuous w := by unfold w a; fun_prop
  have nz (z : Disk k) (h : z.val ≠ y) : w z ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    have h₁ : ‖z.val‖ ≤ 1 := by simpa using mem_closedBall.mp z.property
    have h₂ : ‖y‖ < 1/4 := by simpa using mem_ball.mp hy
    have h₃ : 0 ≤ a z := le_min zero_le_one (by linarith)
    have h₄ : ‖z.val‖ ≤ ‖y‖ := by
      rw [eq,norm_smul,Real.norm_of_nonneg h₃]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)
    have ha : a z = 1 := min_eq_left (by linarith)
    exact h (by rw [eq,ha,one_smul])
  let v (z : Disk k) := ‖w z‖⁻¹ • w z
  have norm1 (z : Disk k) (h : w z ≠ 0) : ‖v z‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)]
  have hv (z : Disk k) : v z ∈ Disk k := by
    rw [Disk,mem_closedBall,dist_zero_right]
    by_cases h : w z = 0
    · simp [v,h]
    exact (norm1 z h).le
  let F (z : Disk k) (t : I) : Disk k :=
    ⟨(1 - (t:ℝ)) • z.val + (t:ℝ) • v z,
      convex_closedBall (0 : Coord k) 1 z.property (hv z)
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..)⟩
  let H (z : Disk k) : C(I,Disk k) := ⟨F z,by unfold F; fun_prop⟩
  refine ⟨H,ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_,?_,?_,?_⟩
  · apply continuousOn_of_forall_continuousAt
    intro p hp
    have cv : ContinuousAt (fun q : Disk k × I => v q.1) p :=
      (((hw.comp continuous_fst).norm.continuousAt.inv₀
        (norm_ne_zero_iff.mpr (nz p.1 hp.1))).smul (hw.comp continuous_fst).continuousAt)
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact ((((continuousAt_const (y := (1 : ℝ))).sub continuous_snd.subtype_val.continuousAt).smul
      continuous_fst.subtype_val.continuousAt).add
      (continuous_snd.subtype_val.continuousAt.smul cv))
  · intro z; apply Subtype.ext; simp [H,F]
  · intro z t
    have hz : ‖z.val‖ = 1 := by simp
    have vz : v (boundaryInclusion _ z) = z.val := by
      simp [v,w,a,boundaryInclusion,hz]
    apply Subtype.ext
    change (1 - (t:ℝ)) • z.val + (t:ℝ) • v (boundaryInclusion _ z) = z.val
    rw [vz,← add_smul,sub_add_cancel,one_smul]
  · intro z h
    simpa [H,F,Sphere] using norm1 z (nz z h)

-- Descend the deformation as a map to paths. The closed-set test then only
-- involves the original attachment, even when the base lacks separation axioms.
private theorem push (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c}))
    (y : OpenDisk (R.dim c)) (hy : y.val ∈ ball 0 (1/4)) :
    ∃ G : X → C(I,X),
      ContinuousOn (fun x : R.part S => G x.val)
        {x | x.val ≠ R.chart c (interiorInclusion _ y)} ∧
      (∀ x, G x 0 = x) ∧
      (∀ x ∈ A, ∀ t, G x t = x) ∧
      ∀ x ∈ R.part S, x ≠ R.chart c (interiorInclusion _ y) → G x 1 ∈ R.part (S \ {c}) := by
  classical
  obtain ⟨H,cont,start,fix,finish⟩ := radial y.val hy
  let f : C(Disk (R.dim c),X) := ⟨R.chart c,(R.chart c).continuous⟩
  let G (x : X) : C(I,X) := if h : x ∈ R.cell c then
    f.comp (H (interiorInclusion _ (Classical.choose h))) else ContinuousMap.const I x
  have same (x) (h : x ∉ R.cell c) : G x = ContinuousMap.const I x := by
    unfold G; rw [dite_eq_right h]
  have disk (z : Disk (R.dim c)) : G (R.chart c z) = f.comp (H z) := by
    rcases casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
    · have h : R.chart c (interiorInclusion _ w) ∈ R.cell c := ⟨w,rfl⟩
      unfold G
      rw [dite_eq_left h,show Classical.choose h = w from R.inj c (Classical.choose_spec h)]
    · rw [same _ (R.apart (R.boundaryRest hs hc ht w))]
      apply ContinuousMap.ext
      intro t
      rw [ContinuousMap.comp_apply,fix]; rfl
  refine ⟨G,?_,?_,?_,?_⟩
  · let q := R.chart c (interiorInclusion _ y)
    have hq : q ∈ R.cell c := ⟨y,rfl⟩
    apply _root_.continuousOn_iff'.mpr
    intro U hu
    let W := {x | x ≠ q} ∩ G ⁻¹' U
    refine ⟨Subtype.val ⁻¹' W,R.testOpen hs hc ht W ?_ ?_,?_⟩
    · have e : (Subtype.val : R.part (S \ {c}) → X) ⁻¹' W =
          (fun x : R.part (S \ {c}) => ContinuousMap.const I x.val) ⁻¹' U := by
        ext x
        have hn := R.apart x.property
        change x.val ≠ q ∧ G x.val ∈ U ↔ _
        rw [same _ hn,and_iff_right (show x.val ≠ q from fun e => hn (e.symm ▸ hq))]
        rfl
      rw [e]
      exact hu.preimage (ContinuousMap.continuous_const'.comp continuous_subtype_val)
    · have e : R.chart c ⁻¹' W =
          {z : Disk (R.dim c) | z.val ≠ y.val} ∩ (fun z => f.comp (H z)) ⁻¹' U := by
        ext z
        change R.chart c z ≠ q ∧ G (R.chart c z) ∈ U ↔ z.val ≠ y.val ∧ _
        rw [disk]
        apply and_congr_left
        intro _
        apply not_congr
        constructor
        · intro eq
          have hz := (R.diskCell hs hc ht z).mp (eq.symm ▸ hq)
          exact congrArg Subtype.val (show (⟨z.val,hz⟩ : OpenDisk (R.dim c)) = y from R.inj c eq)
        · intro eq
          exact congrArg (R.chart c) (show z = interiorInclusion _ y from Subtype.ext eq)
      rw [e]
      have cc : Continuous (fun g : C(I,Disk (R.dim c)) => f.comp g) := by fun_prop
      exact (cc.comp_continuousOn cont).isOpen_inter_preimage
        (isOpen_ne_fun continuous_subtype_val continuous_const) hu
    · ext x
      exact ⟨fun h => ⟨⟨h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  · intro x
    by_cases h : x ∈ R.cell c
    · obtain ⟨z,rfl⟩ := h
      rw [Function.comp_apply,disk,ContinuousMap.comp_apply,start]; rfl
    rw [same x h]; rfl
  · intro x hx t
    rw [same x (R.apart (S := S) (Or.inl hx))]; rfl
  intro x hx hn
  by_cases h : x ∈ R.cell c
  · obtain ⟨z,rfl⟩ := h
    let b := interiorInclusion _ z
    have ne : b.val ≠ y.val := fun e => hn (congrArg (R.chart c) (Subtype.ext e))
    rw [Function.comp_apply,disk,ContinuousMap.comp_apply]
    exact R.boundaryRest hs hc ht ⟨_,finish b ne⟩
  rw [same x h]
  rcases hx with hx|hx
  · exact .inl hx
  obtain ⟨b,hb,k⟩ := mem_iUnion₂.mp hx
  exact (StagedAttachment.partMem R k).mpr ⟨hb,fun e => h ((show b = c from e) ▸ k)⟩

private theorem removeCell (hs : R.stable S) (hc : c ∈ S) (ht : R.stable (S \ {c}))
    {n : ℕ} (hn : n < (R.dim c)) (B : Set (UnitCube n)) (f : C(UnitCube n,X))
    (hb : MapsTo f B A) (hf : ∀ z, f z ∈ R.part S) :
    ∃ g : C(UnitCube n,X), f.HomotopicRel g B ∧ ∀ z, g z ∈ R.part (S \ {c}) := by
  let u : C(UnitCube n,R.part S) := ⟨fun z => ⟨f z,hf z⟩,f.continuous.subtype_mk _⟩
  obtain ⟨H,y,hH,h₀,hfix,hy,avoid⟩ :=
    Homotopy.HAttConn.miss (R.patch hs hc ht) hn u
  have small : y ∈ ball (0 : Coord (R.dim c)) (1/4) := hy
  let w : OpenDisk (R.dim c) := ⟨y,ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) small⟩
  obtain ⟨G,hG,g₀,gfix,gend⟩ := R.push hs hc ht w small
  let v : C(UnitCube n,R.part S) :=
    ⟨fun z => H (1,z), hH.comp (continuous_const.prodMk continuous_id)⟩
  have ne (z) : (v z).val ≠ R.chart c (interiorInclusion _ w) :=
    fun e => avoid z (Subtype.ext (e.trans (R.localChart_apply hs hc ht w).symm))
  let a : C(UnitCube n,X) := ⟨fun z => (v z).val,v.continuous.subtype_val⟩
  have first : f.HomotopicRel a B := by
    exact ⟨{
      toFun := fun p => (H p).val
      continuous_toFun := hH.subtype_val
      map_zero_left := fun z => congrArg Subtype.val (h₀ z)
      map_one_left := fun _ => rfl
      prop' := fun t z hz => congrArg Subtype.val (hfix t z
        (R.apart (S := S) (c := c) (x := f z) (Or.inl (hb hz)))) }⟩
  have cont : Continuous (fun z => G (a z)) :=
    hG.comp_continuous v.continuous ne
  refine ⟨⟨fun z => G (a z) 1,cont.eval continuous_const⟩,first.trans ?_,
    fun z => gend _ (v z).property (ne z)⟩
  exact ⟨{
    toFun := fun p => G (a p.2) p.1
    continuous_toFun := (cont.comp continuous_snd).eval continuous_fst
    map_zero_left := fun z => g₀ _
    map_one_left := fun _ => rfl
    prop' := fun t z hz => gfix _ ((first.fst_eq_snd hz) ▸ hb hz) t }⟩

theorem compressCube {n : ℕ} (hn : ∀ c : R.Label, n < (R.dim c))
    (B : Set (UnitCube n)) (f : C(UnitCube n,X)) (hb : MapsTo f B A) :
    ∃ g : C(UnitCube n,X), f.HomotopicRel g B ∧ ∀ z, g z ∈ A := by
  classical
  obtain ⟨hitsFin,S,fin,hs,hitsSub,sub⟩ := compactContainment R (range f) (isCompact_range f.continuous)
  obtain ⟨s,rfl⟩ := fin.exists_finset_coe
  have hf : ∀ z, f z ∈ R.part s := fun z => sub ⟨z,rfl⟩
  clear sub fin hitsFin hitsSub
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨f,.refl _,by simpa [part] using hf⟩
    obtain ⟨c,hc,hmax⟩ := s.exists_max_image (fun b => (R.wf.apply b).rank) h
    have maximal : ∀ b ∈ (s : Set R.Label), ¬ R.before c b :=
      fun b hb rel => (hmax b hb).not_gt (Acc.rank_lt_of_rel (R.wf.apply b) rel)
    have ht := R.stable_delete_max hs c maximal
    obtain ⟨g,H,hg⟩ := R.removeCell hs hc ht (hn c) B f hb hf
    rw [← Finset.coe_erase] at ht hg
    obtain ⟨k,K,hk⟩ := ih _ (Finset.erase_ssubset hc) g
      (fun _ hx => (H.fst_eq_snd hx) ▸ hb hx) ht hg
    exact ⟨k,H.trans K,hk⟩

end JointTopology.StagedAttachment

namespace JointTopology.RelativeCWAttachment
open private stageMono old lower nextStage RelativeCWAttachment.uniqueCell cover interiorInj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)

private theorem stageClosed (F : Set X)
    (ha : IsClosed ((Subtype.val : A → X) ⁻¹' F)) (n : ℕ)
    (hd : ∀ c : R.Label, c.1 < n → IsClosed (R.chart c ⁻¹' F)) :
    IsClosed ((Subtype.val : R.stage n → X) ⁻¹' F) := by
  induction n with
  | zero => rw [R.initial]; exact ha
  | succ n ih =>
    apply (R.layer n).quotient_map.isCoinducing.isClosed_preimage.mp
    exact isClosed_sum_iff.mpr ⟨ih (fun c h => hd c (Nat.lt_succ_of_lt h)),
      isClosed_sigma_iff.mpr (fun i => hd ⟨n,i⟩ (Nat.lt_succ_self n))⟩

/-- Ordinary dimension layers have a well-founded attachment order by dimension. -/
def toStaged : StagedAttachment X A where
  Label := R.Label
  dim := Sigma.fst
  before := fun b c => b.1 < c.1
  wf := (measure (fun b : R.Label => b.1)).wf
  chart := fun c => ⟨R.chart c, ((R.layer c.1).disk c.2).continuous.subtype_val⟩
  fresh := by
    intro c x hx
    have hx0 := (show A ⊆ R.stage 0 by rw [R.initial]) hx
    exact Nat.not_lt_zero _ (lower R (c := c) ⟨x,rfl⟩ hx0)
  distinct := fun c d x y h => RelativeCWAttachment.uniqueCell R ⟨x,rfl⟩ ⟨y,h.symm⟩
  inj := fun c _ _ => interiorInj R c
  cover := cover R
  prior := fun c => R.stage c.1
  prior_eq := by
    intro c
    ext x
    constructor
    · intro hx
      rcases cover R x with ha|⟨b,hb⟩
      · exact .inl ha
      exact .inr (mem_iUnion₂.mpr ⟨b,lower R hb hx,hb⟩)
    · rintro (ha|h)
      · have ha0 := (show A ⊆ R.stage 0 by rw [R.initial]) ha
        exact stageMono R (Nat.zero_le _) ha0
      obtain ⟨b,hb,k⟩ := mem_iUnion₂.mp h
      exact stageMono R hb (nextStage R (c := b) k)
  boundary := old R
  prior_weak := fun c F ha hd => R.stageClosed F ha c.1 hd
  weak := fun F ha hd => (R.final_topology F).mpr fun n =>
    R.stageClosed F ha n (fun c _ => hd c)

theorem compressCube {n : ℕ} (hn : ∀ c : R.Label, n < c.1)
    (B : Set (UnitCube n)) (f : C(UnitCube n,X)) (hb : MapsTo f B A) :
    ∃ g : C(UnitCube n,X), f.HomotopicRel g B ∧ ∀ z, g z ∈ A :=
  R.toStaged.compressCube hn B f hb

end JointTopology.RelativeCWAttachment


namespace JointTopology.Homotopy.HAttConn
open HRel.Spec C1_2.Spec
variable {X : Type u} [TopologicalSpace X] {A : Set X}

private theorem trivialClass (R : StagedAttachment X A) {n : ℕ}
    (hn : ∀ c : R.Label, n + 1 < (R.dim c)) (x : A) (r : relativePi n A x) :
    r = constantClass n A x := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep r
  let f : C(UnitCube (n+1),X) := a.val.comp ⟨C1_4.splitCube,C1_4.split_continuous⟩
  obtain ⟨g,⟨H⟩,hg⟩ := R.compressCube hn (f ⁻¹' A) f (fun _ h => h)
  have e (p : UnitCube n × I) : f (snoc p) = a.val p :=
    congrArg a.val (C1_4.split_join p)
  have fixed (t : I) (p : UnitCube n × I) (h : a.val p ∈ A) :
      H (t,snoc p) = a.val p :=
    (H.eq_fst t (show f (snoc p) ∈ A from (e p).symm ▸ h)).trans (e p)
  let b : C(UnitCube n × I,X) := g.comp ⟨snoc,C1_2.snocContinuous⟩
  have first : ContinuousMap.HomotopicWith a.val b (admissible n A x) := by
    refine ⟨{
      toFun := fun p => H (p.1,snoc p.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        (C1_2.snocContinuous.comp continuous_snd))
      map_zero_left := fun p => (H.apply_zero _).trans (e p)
      map_one_left := fun p => H.apply_one _
      prop' := ?_ }⟩
    intro t
    constructor
    · intro p hp
      have he := a.property.1 p hp
      exact (fixed t p (he.symm ▸ x.property)).trans he
    · intro p hp
      have h := a.property.2 hp
      exact (fixed t p h).symm ▸ h
  have bj (p) (hp : p ∈ J n) : b p = x.val := by
    have he := a.property.1 p hp
    exact (H.apply_one (snoc p)).symm.trans ((fixed 1 p (he.symm ▸ x.property)).trans he)
  apply Quotient.sound
  change ContinuousMap.HomotopicWith a.val (ContinuousMap.const _ x.val) (admissible n A x)
  apply first.trans
  refine ⟨{
    toFun := fun p => b (p.2.1,p.2.2 * σ p.1)
    continuous_toFun := by fun_prop
    map_zero_left := by intro p; simp
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro p
    rw [unitInterval.symm_one,mul_zero]
    exact bj _ (Or.inr rfl)
  intro t
  constructor
  · intro p hp
    apply bj
    exact hp.imp_right (fun h => by change p.2 = 0 at h; simp [h])
  · intro p _
    exact hg _

theorem stagedConnectivity : Spec.stagedConnectivity.{u} := by
  intro X _ A d hd R dim
  constructor
  · intro z
    obtain ⟨g,⟨H⟩,hg⟩ := R.compressCube (n := 0) (fun c => hd.trans (dim c))
      ∅ (ContinuousMap.const _ z) (fun _ h => False.elim h)
    exact ⟨⟨g 0,hg 0⟩,⟨{
      toFun := fun t => H (t,0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero _
      target' := H.apply_one _ }⟩⟩
  intro n hn x
  have h := trivialClass R (n := n) (fun c => by have := dim c; omega) x
  exact ⟨fun a b => (h a).trans (h b).symm⟩

theorem connectivity : Spec.connectivity.{u} := by
  rintro X _ A d hd ⟨R,low⟩
  exact stagedConnectivity hd R.toStaged (fun c =>
    le_of_not_gt fun h => (low c.1 h).false c.2)

theorem comparison : Spec.comparison.{u} := comparison_of connectivity

end JointTopology.Homotopy.HAttConn
