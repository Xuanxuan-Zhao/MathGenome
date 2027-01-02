import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationTransfer
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesUnion
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism

noncomputable section
namespace IndexGeometry.TOP05.JamesUnion
open ThomTowerSpec JamesUnionSpec P202Specs.Topology JointTopology.Homotopy
open scoped OnePoint unitInterval
open KTheoryFoundations.Topology

section
variable {X : Type} [TopologicalSpace X] {D : ℕ → Type} [∀ i, TopologicalSpace (D i)]
    {f : ∀ i, C(D i,X)}

theorem val_injective : Function.Injective (Union.compare f) := by
  rintro ⟨x,h⟩ ⟨y,g⟩ (e : x = y)
  cases e
  rfl

/-- A sequence leaving successively larger stages cannot come from a compact family.
Each tail is closed because it meets every stage in only finitely many points. -/
theorem compact_stage [T1Space X] (mono : Monotone (fun i => Set.range (f i)))
    {K : Type} [TopologicalSpace K] [CompactSpace K] (g : C(K,Union f)) :
    ∃ i, ∀ x, (g x).val ∈ Set.range (f i) := by
  by_contra! h
  choose x hx using h
  let y (n : ℕ) := g (x n)
  let T (n : ℕ) := y '' Set.Ici n
  have cl (n : ℕ) : IsClosed (T n) := by
    rw [← isOpen_compl_iff]
    intro i
    let S := (fun m => (y m).val) '' (Set.Ici n ∩ Set.Iio i)
    have fs : S.Finite := ((Set.finite_Iio i).inter_of_right _).image _
    have eq : Union.stage f i ⁻¹' T n = f i ⁻¹' S := by
      ext a
      constructor
      · rintro ⟨m,hm,he⟩
        have e : (y m).val = f i a := congrArg (Union.compare f) he
        exact ⟨m, ⟨hm, lt_of_not_ge fun hi => hx m (mono hi ⟨a,e.symm⟩)⟩,e⟩
      · rintro ⟨m,⟨hm,_⟩,he⟩
        exact ⟨m,hm,val_injective (f := f) he⟩
    rw [Set.preimage_compl, eq]
    exact (fs.isClosed.preimage (f i).continuous).isOpen_compl
  have cp (n : ℕ) := (cl n).preimage g.continuous
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => g ⁻¹' T n)
    (fun n => Set.preimage_mono (Set.image_mono (Set.Ici_subset_Ici.mpr n.le_succ)))
    (fun n => ⟨x n,n,Set.mem_Ici.mpr le_rfl,rfl⟩) (cp 0).isCompact cp
  obtain ⟨i,hi⟩ := (g a).mem
  obtain ⟨m,hm,he⟩ := Set.mem_iInter.mp ha i
  exact hx m (mono hm (show (y m).val ∈ Set.range (f i) by rw [he]; exact hi))

end

variable {k : ℕ} {b : Target k}

theorem nested (J : JamesMaps k b) : Monotone (fun i => Set.range (J.run i)) := by
  apply monotone_nat_of_le_succ
  rintro i _ ⟨a,rfl⟩
  induction a using Quot.inductionOn with
  | _ x => exact ⟨_,J.compatible i x⟩

theorem compatibility (hs : stages) (ht : pullbackTower)
    (j : PointedMap _ _ (base k) (base (k+1))) (p : C(G (k+1), Target k))
    (hp : C1_5.Spec.IsSerreFibration p) (hj : Topology.IsEmbedding j.map)
    (hr : Set.range j.map = {z | p z = p (base (k+1))})
    (J : JamesMaps k (p (base (k+1)))) : Compatibility p J j := by
  obtain ⟨⟨e,he⟩, h⟩ := ht k j p hp hj hr J
  refine ⟨?_,⟨e,he⟩,?_⟩
  · apply Path.ext
    funext t
    exact (J.formula 0 (fun _ => ∞) t).trans J.pole
  intro i
  obtain ⟨a,_,ha,_⟩ := hs (Coord k) i
  obtain ⟨_,_,u,hu,eu,_⟩ := h i
  have eq (z) : J.run (i+1) (a z) = J.run i z := by
    induction z using Quot.inductionOn with
    | _ x => rw [ha, J.compatible]
  refine ⟨a,u,?_,hu,ha,fun x => val_injective (eq x),?_,fun z => val_injective (eu z)⟩
  · apply (J.embedding (i+1)).of_comp_iff.mp
    rw [show J.run (i+1) ∘ a = J.run i from funext eq]
    exact J.embedding i
  · intro z
    apply (J.embedding (i+1)).injective
    rw [(u z).property,eu,eq,z.property]


section
open HCG
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Turn ordinary cube lifting into lifting a homotopy constant on the rim.
Use the prism homeomorphism to move the bottom and sides to the bottom. -/
theorem lift_rel (q : C(E,B)) (hq : diskLifts q) {n : ℕ}
    (v : C(UnitCube n,E)) (w : C(UnitCube n,B))
    (H : (q.comp v).HomotopyRel w (CubeBoundary n)) :
    ∃ u : C(UnitCube n,E), (∀ x, q (u x) = w x) ∧
      Nonempty (v.HomotopyRel u (CubeBoundary n)) := by
  obtain ⟨e,he⟩ := HPrism.prismHomeomorph n
  let h : C(HCG.Spec.kProd (UnitCube n) I,B) :=
    ⟨_,H.continuous.comp (continuous_swap.comp (e.continuous.comp HCGMaps.forgetContinuous))⟩
  let a : C(UnitCube n,E) :=
    ⟨fun x => v (e (x,0)).1,v.continuous.comp
      (e.continuous.comp (continuous_id.prodMk continuous_const)).fst⟩
  have init (x) : q (a x) = h (forgetK.symm (x,(0 : I))) := by
    change q (v (e (x,0)).1) = H ((e (x,0)).2,(e (x,0)).1)
    rcases (he (x,0)).mpr rfl with hx|hx
    · rw [hx,H.apply_zero]; rfl
    · exact (H.eq_fst _ hx).symm
  obtain ⟨L,hL,proj⟩ := hq n h a init
  let R : C(I × UnitCube n,E) :=
    ⟨_,L.continuous.comp ((HCGMaps.product _ _).comp (e.symm.continuous.comp continuous_swap))⟩
  have fixed (t : I) (x : UnitCube n) (hx : t = 0 ∨ x ∈ CubeBoundary n) :
      R (t,x) = v x := by
    have ht : (e.symm (x,t)).2 = 0 := (he _).mp (by rw [e.apply_symm_apply]; exact hx)
    have eq : ((e.symm (x,t)).1,(0 : I)) = e.symm (x,t) := by rw [← ht]
    change L (forgetK.symm (e.symm (x,t))) = v x
    calc
      _ = L (forgetK.symm ((e.symm (x,t)).1,0)) := congrArg _ (congrArg _ eq.symm)
      _ = v (e ((e.symm (x,t)).1,0)).1 := hL _
      _ = v x := by rw [eq,e.apply_symm_apply]
  let u : C(UnitCube n,E) := ⟨fun x => R (1,x),R.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨u,?_,⟨{ toFun := R
                  continuous_toFun := R.continuous
                  map_zero_left := fun x => fixed 0 x (.inl rfl)
                  map_one_left := fun _ => rfl
                  prop' := fun t x hx => fixed t x (.inr hx) }⟩⟩
  intro x
  have aux (z : UnitCube n × I) :
      q (L (forgetK.symm z)) = H ((e z).2,(e z).1) := proj z.1 z.2
  exact (aux (e.symm (x,1))).trans (by rw [e.apply_symm_apply]; exact H.apply_one x)
end

variable (p : C(G (k+1), Target k)) (J : JamesMaps k (p (base (k+1))))

def project : C(PullLimit p J, JamesLimit J) where
  toFun z := ⟨loopMap p (base (k+1)) z.val, by
    obtain ⟨i,a,ha⟩ := z.mem
    exact ⟨i,a.val.1,a.property.trans (congrArg (loopMap p (base (k+1))) ha)⟩⟩
  continuous_toFun := by
    apply continuous_def.mpr
    intro S hS i
    let l := (Union.incl J.run i).comp (leftProjection p J i)
    convert hS.preimage l.continuous using 1
    ext a
    exact iff_of_eq (congrArg (· ∈ S) (val_injective (f := J.run) a.property.symm))

theorem factor {K : Type} [TopologicalSpace K] [CompactSpace K]
    (w : C(K,JamesLimit J)) :
    ∃ i, ∃ a : C(K,James (Coord k) i), ∀ x, J.run i (a x) = (w x).val := by
  let b := p (base (k+1))
  let : T2Space (Path b b) :=
    (show Topology.IsEmbedding (fun γ : Path b b => (γ : C(I,Target k))) from
      ⟨⟨rfl⟩, fun _ _ e => Path.ext (funext fun t => congrArg (fun g : C(I,Target k) => g t) e)⟩).t2Space
  obtain ⟨i,h⟩ := compact_stage (nested J) w
  choose a ha using h
  refine ⟨i,⟨a,(J.embedding i).isEmbedding.continuous_iff.mpr ?_⟩,ha⟩
  rw [show J.run i ∘ a = (Union.compare J.run) ∘ w from funext ha]
  exact (Union.compare J.run).continuous.comp w.continuous

/-- Compact cubes in the James union use one finite stage. Lift their comparison
homotopy relative to the rim, then pair its endpoint with the finite-stage map. -/
theorem pull_weak (hl : diskLifts (loopMap p (base (k+1))))
    (hw : IsWeakHomotopyEquivalence (Union.compare J.run)) :
    IsWeakHomotopyEquivalence (Union.compare (second p J)) := by
  have hw := (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
    ((whiteheadCompatibility _).mpr hw)
  apply (whiteheadCompatibility _).mp
  apply (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
  intro n r v hr
  let q := loopMap p (base (k+1))
  obtain ⟨w,_,⟨H⟩⟩ := hw n ((project p J).comp r) (q.comp v) (fun x => congrArg q (hr x))
  obtain ⟨u,hu,⟨L⟩⟩ := lift_rel q hl v _ H
  obtain ⟨i,a,ha⟩ := factor p J w
  let m : C(UnitCube n,Pull p J i) :=
    ⟨fun x => ⟨(a x,u x),(ha x).trans (hu x).symm⟩,
      (a.continuous.prodMk u.continuous).subtype_mk _⟩
  refine ⟨(Union.incl (second p J) i).comp m,?_,⟨L⟩⟩
  intro x
  exact val_injective (f := second p J) ((L.fst_eq_snd x.property).symm.trans (hr x).symm)


theorem assemble (james : jamesLayer → stages → cells →
    ∀ k : ℕ, 1 ≤ k → ∀ (b : Target k) (J : JamesMaps k b),
      IsWeakHomotopyEquivalence (Union.compare J.run)) :
    JamesUnionSpec.unionEquivalences := by
  intro jl hs hc hl ht k hk j p hp hj hr J
  have hw := james jl hs hc k hk _ J
  exact ⟨compatibility hs ht j p hp hj hr J,hw,pull_weak p J (hl p hp _) hw⟩


namespace PartialWord
open KTheoryFoundations.QuasifibrationExcisionSpec
open private loopsToFiber_weakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping

variable (M : JamesMaps k b)

def segment (i : ℕ) : C(James (Coord k) i × I,C(I,Target k)) :=
  ContinuousMap.curry ⟨fun z => M.run i z.1.1 (z.1.2 * z.2),
    ((M.run i).continuous.comp continuous_fst.fst).eval (continuous_fst.snd.mul continuous_snd)⟩

abbrev Total := JamesUnionSpec.Union (segment M)

def endpoint : C(Total M,Target k) :=
  ⟨fun z => z.val 1,(Union.compare (segment M)).continuous.eval continuous_const⟩

def cut (z : Total M) (s : I) : Total M :=
  ⟨⟨fun t => z.val (s*t), z.val.continuous.comp (continuous_const.mul continuous_id)⟩,by
    obtain ⟨i,⟨a,u⟩,ha⟩ := z.mem
    refine ⟨i,(a,u*s),?_⟩
    ext t : 1
    change M.run i a (u*s*t) = z.val (s*t)
    rw [← ha, mul_assoc]; rfl⟩

theorem from_stage {X D' : Type} [TopologicalSpace X] [TopologicalSpace D']
    {D : ℕ → Type} [∀ i, TopologicalSpace (D i)] (f : ∀ i, C(D i,X))
    (g : JamesUnionSpec.Union f → D')
    (h : ∀ i, Continuous (fun x => g (Union.stage f i x))) : Continuous g :=
  continuous_def.mpr fun _ hs i => hs.preimage (h i)

theorem cut_cont : Continuous (fun z : Total M × I => cut M z.1 z.2) := by
  have h (z : Total M) : Continuous (cut M z) := by
    obtain ⟨i,a,ha⟩ := z.mem
    have e : cut M z = fun s => Union.incl (segment M) i (a.1,a.2*s) := by
      funext s
      apply val_injective
      change (cut M z s).val = segment M i _
      ext t : 1
      change z.val (s*t) = M.run i a.1 (a.2*s*t)
      rw [← ha,mul_assoc]; rfl
    rw [e]
    exact (Union.incl _ i).continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  let g : Total M → C(I,Total M) := fun z => ⟨_,h z⟩
  have cg : Continuous g := by
    apply from_stage
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    have e : Function.uncurry (fun x => g (Union.stage (segment M) i x)) =
        fun z => Union.incl (segment M) i (z.1.1,z.1.2*z.2) := by
      funext z
      apply val_injective (f := segment M)
      change (cut M _ _).val = segment M i _
      ext t : 1
      change M.run i z.1.1 (z.1.2*(z.2*t)) = M.run i z.1.1 (z.1.2*z.2*t)
      rw [mul_assoc]
    rw [e]
    exact (Union.incl _ i).continuous.comp (continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd))
  exact (cg.comp continuous_fst).eval continuous_snd

def center : Total M :=
  Union.stage (segment M) 0 (Quot.mk _ (fun _ => ∞),0)

theorem start (z : Total M) : z.val 0 = b := by
  obtain ⟨i,a,h⟩ := z.mem
  rw [← h]
  change M.run i a.1 (a.2*0) = b
  rw [mul_zero,Path.source]

theorem center_eq (t : I) : (center M).val t = b := by
  change M.run 0 _ (0*t) = b
  rw [zero_mul,Path.source]

def contract : (ContinuousMap.id (Total M)).Homotopy (ContinuousMap.const _ (center M)) where
  toFun z := cut M z.2 (unitInterval.symm z.1)
  continuous_toFun := (cut_cont M).comp (continuous_snd.prodMk
    (unitInterval.continuous_symm.comp continuous_fst))
  map_zero_left z := by
    apply val_injective (f := segment M)
    change (cut M z _).val = z.val
    ext t : 1
    change z.val (unitInterval.symm 0*t) = z.val t
    simp
  map_one_left z := by
    apply val_injective (f := segment M)
    change (cut M z _).val = (center M).val
    ext t : 1
    change z.val (unitInterval.symm 1*t) = (center M).val t
    simp [start,center_eq]


def full (z : JamesLimit M) : Total M :=
  ⟨z.val.toContinuousMap,by
    obtain ⟨i,a,ha⟩ := z.mem
    refine ⟨i,(a,1),?_⟩
    ext t : 1
    change M.run i a (1*t) = z.val t
    rw [one_mul,ha]⟩

theorem full_cont : Continuous (full M) := by
  apply from_stage
  intro i
  have e : (fun x => full M (Union.stage M.run i x)) =
      fun x => Union.incl (segment M) i (x,1) := by
    funext x
    apply val_injective (f := segment M)
    change (M.run i x).toContinuousMap = segment M i (x,1)
    ext t : 1
    change M.run i x t = M.run i x (1*t)
    rw [one_mul]
  rw [e]
  exact (Union.incl _ i).continuous.comp (continuous_id.prodMk continuous_const)

def includeFiber : C(JamesLimit M,StrictFiber (endpoint M) b) :=
  ⟨fun z => ⟨full M z,z.val.target⟩,(full_cont M).subtype_mk _⟩

def basedEnd : BasedMap (center M) b := ⟨endpoint M,center_eq M 1⟩

def tail (x : I × JamesLimit M) : C(I,Target k) :=
  ⟨fun t => x.2.val (unitInterval.symm (unitInterval.symm x.1 * unitInterval.symm t)), by fun_prop⟩

theorem tail_cont : Continuous (tail M) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((Union.compare M.run).continuous.comp continuous_fst.snd).eval (by fun_prop)

def track : ((loopsToFiber (basedEnd M)).map.comp (Union.compare M.run)).Homotopy
    ((strictFiberInclusion (endpoint M) b).comp (includeFiber M)) where
  toFun z := ⟨(cut M (full M z.2) z.1,tail M z),by
    change z.2.val (unitInterval.symm (unitInterval.symm z.1 * unitInterval.symm 0)) =
      z.2.val (z.1*1)
    simp,by
    change z.2.val (unitInterval.symm (unitInterval.symm z.1 * unitInterval.symm 1)) = b
    simp⟩
  continuous_toFun := (((cut_cont M).comp (((full_cont M).comp continuous_snd).prodMk
    continuous_fst)).prodMk (tail_cont M)).subtype_mk _
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · apply val_injective (f := segment M)
      change (cut M (full M z) 0).val = (center M).val
      ext t : 1
      change z.val (0*t) = (center M).val t
      simp [center_eq]
    · ext t : 1
      change z.val (unitInterval.symm (unitInterval.symm 0 * unitInterval.symm t)) = z.val t
      simp
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · apply val_injective (f := segment M)
      change (cut M (full M z) 1).val = (full M z).val
      ext t : 1
      change z.val (1*t) = z.val t
      simp
    · ext t : 1
      change z.val (unitInterval.symm (unitInterval.symm 1 * unitInterval.symm t)) = b
      simp

theorem of_quasifibration (hq : IsQuasifibration (endpoint M))
    (hi : IsWeakHomotopyEquivalence (includeFiber M)) :
    IsWeakHomotopyEquivalence (Union.compare M.run) := by
  apply P202.Topology.weakHomotopyEquivalence_of_comp _ (loopsToFiber (basedEnd M)).map
  · exact (whiteheadCompatibility _).mp (loopsToFiber_weakEquivalence
      (A := TopCat.of (Total M)) (B := TopCat.of (Target k)) (basedEnd M) (contract M))
  · exact P202.Topology.weakHomotopyEquivalence_of_homotopic ⟨(track M).symm⟩
      (P202.Topology.weakHomotopyEquivalence_comp _ _ hi ((whiteheadCompatibility _).mp (hq b)))


open JointGeometry.Spectra.Specs ThomLevels
open private collapseRel_eq_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

theorem before (l : List (OnePoint (Coord k))) (hl : ∀ x ∈ l, x ≠ ∞)
    {r : ℝ} (hr : r ≤ 0) : traceWord M.weight l r = (suspension (compactify (Coord k))).point := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [traceWord, dite_eq_right (fun h => hr.not_gt h.1)]
    exact ih (fun y hy => hl y (.tail x hy)) (sub_nonpos.mpr (hr.trans (M.pos x (hl x (.head _))).le))

/-- At a return to the pole, the initial segment consists of whole letters. -/
theorem seam (l : List (OnePoint (Coord k))) (hl : ∀ x ∈ l, x ≠ ∞)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ duration M.weight l)
    (h : traceWord M.weight l d = (suspension (compactify (Coord k))).point) :
    ∃ m : List (OnePoint (Coord k)), m.length ≤ l.length ∧ (∀ x ∈ m, x ≠ ∞) ∧
      duration M.weight m = d ∧ ∀ r ≤ d, traceWord M.weight l r = traceWord M.weight m r := by
  induction l generalizing d with
  | nil => exact ⟨[],le_rfl,hl,le_antisymm hd hd',fun _ _ => rfl⟩
  | cons x xs ih =>
    rcases hd.eq_or_lt with e|pos
    · subst d
      exact ⟨[],Nat.zero_le _,by simp,rfl,fun _ hr => before M _ hl hr⟩
    have hx := hl x (.head _)
    have hw := M.pos x hx
    have le : M.weight x ≤ d := by
      by_contra! lt
      rw [traceWord,dite_eq_left ⟨pos,lt⟩] at h
      let u : I := ⟨d / M.weight x,(div_pos pos hw).le,((div_lt_one hw).mpr lt).le⟩
      let S := fun z : I × OnePoint (Coord k) => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = ∞
      rcases (collapseRel_eq_iff (S := S) (u,x) (0,∞)).mp h with e|⟨(e|e|e),_⟩
      · exact hx (congrArg Prod.snd e)
      · exact (div_pos pos hw).ne (congrArg Subtype.val e.symm)
      · exact ((div_lt_one hw).mpr lt).ne (congrArg Subtype.val e)
      · exact hx e
    rw [traceWord,dite_eq_right (fun e => le.not_gt e.2)] at h
    rw [duration] at hd'
    obtain ⟨m,hm,hne,ht,he⟩ := ih (fun y hy => hl y (.tail x hy))
      (sub_nonneg.mpr le) (sub_le_iff_le_add'.mpr hd') h
    refine ⟨x::m,Nat.succ_le_succ hm,?_,?_,?_⟩
    · simp only [List.mem_cons]
      rintro y (rfl|hy)
      · exact hx
      · exact hne y hy
    · rw [duration,ht,add_sub_cancel]
    · intro r hr
      rw [traceWord,traceWord,he _ (sub_le_sub_right hr _)]

theorem at_pole (i : ℕ) (z : James (Coord k) i × I)
    (h : segment M i z 1 = b) :
    ∃ a, segment M i z = (M.run i a).toContinuousMap := by
  classical
  rcases z with ⟨a,s⟩
  induction a using Quot.inductionOn with
  | _ x =>
    let l := reduceWord x
    have hl : ∀ y ∈ l, y ≠ ∞ := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
    have dn (m : List (OnePoint (Coord k))) (hm : ∀ y ∈ m, y ≠ ∞) : 0 ≤ duration M.weight m := by
      induction m with
      | nil => exact le_rfl
      | cons y ys ih => exact add_nonneg (M.pos y (hm y (.head _))).le (ih (fun a ha => hm a (.tail y ha)))
    change M.run i (Quot.mk _ x) (s*1) = b at h
    rw [mul_one,M.formula] at h
    obtain ⟨m,hm,hn,ht,he⟩ := seam M l hl (mul_nonneg s.property.1 (dn l hl))
      (mul_le_of_le_one_left (dn l hl) s.property.2) (M.axis.injective (h.trans M.pole.symm))
    have hi : m.length ≤ i := hm.trans (by
      unfold l reduceWord
      simpa using List.length_filter_le (fun a : OnePoint (Coord k) => decide (a ≠ ∞)) (List.ofFn x))
    obtain ⟨a,ha⟩ := nested M hi (Set.mem_range_self (f := M.run m.length) (Quot.mk _ m.get))
    refine ⟨a,?_⟩
    ext t : 1
    change M.run i (Quot.mk _ x) (s*t) = M.run i a t
    have red : reduceWord m.get = m := by
      rw [reduceWord,List.ofFn_get]
      exact List.filter_eq_self.mpr fun y hy => decide_eq_true (hn y hy)
    rw [ha,M.formula,M.formula,red,ht]
    apply congrArg M.axis
    change traceWord M.weight l (s.val*t.val*duration M.weight l) = _
    rw [mul_comm s.val, mul_assoc]
    exact he _ (mul_le_of_le_one_left (mul_nonneg s.property.1 (dn l hl)) t.property.2)


theorem full_inj : Function.Injective (full M) := by
  intro x y h
  apply val_injective (f := M.run)
  apply Path.ext
  funext t
  exact congrArg (fun z : Total M => z.val t) h

theorem closed_full : Topology.IsClosedEmbedding (full M) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (full_cont M) (full_inj M)
  intro S hS
  rw [← isOpen_compl_iff]
  intro i
  let f : C(James (Coord k) i,C(I,Target k)) :=
    ⟨fun a => (M.run i a).toContinuousMap, continuous_induced_dom.comp (M.run i).continuous⟩
  let T := Union.incl M.run i ⁻¹' S
  have hc : IsClosed (f '' T) :=
    ((hS.preimage (Union.incl M.run i).continuous).isCompact.image f.continuous).isClosed
  have e : Union.stage (segment M) i ⁻¹' (full M '' S) = segment M i ⁻¹' (f '' T) := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      have hz : segment M i z 1 = b :=
        (congrArg (fun u : Total M => u.val 1) he.symm).trans x.val.target
      obtain ⟨a,ha⟩ := at_pole M i z hz
      refine ⟨a,?_,ha.symm⟩
      have eq : Union.incl M.run i a = x := full_inj M
        (Eq.trans (b := Union.stage (segment M) i z) (val_injective (f := segment M) ha.symm) he.symm)
      exact show Union.incl M.run i a ∈ S by rwa [eq]
    · rintro ⟨a,ha,e⟩
      exact ⟨Union.incl M.run i a,ha,val_injective (f := segment M) e⟩
  rw [Set.preimage_compl,e]
  exact (hc.preimage (segment M i).continuous).isOpen_compl

theorem fiber_homeomorph :
    ∃ e : JamesLimit M ≃ₜ StrictFiber (endpoint M) b, ∀ x, e x = includeFiber M x := by
  have emb : Topology.IsEmbedding (includeFiber M) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp (closed_full M).isEmbedding
  have surj : Function.Surjective (includeFiber M) := by
    intro z
    obtain ⟨i,a,h⟩ := z.val.mem
    obtain ⟨x,hx⟩ := at_pole M i a ((congrArg (fun f : C(I,Target k) => f 1) h).trans z.property)
    exact ⟨Union.incl M.run i x,Subtype.ext (val_injective (f := segment M) (hx.symm.trans h))⟩
  exact ⟨emb.toHomeomorphOfSurjective surj,fun _ => rfl⟩

theorem comparison (hq : IsQuasifibration (endpoint M)) :
    IsWeakHomotopyEquivalence (Union.compare M.run) := by
  obtain ⟨e,he⟩ := fiber_homeomorph M
  apply of_quasifibration M hq
  rw [show includeFiber M = (e : C(_, _)) from ContinuousMap.ext fun x => (he x).symm]
  exact P202.Topology.homeomorph_weakHomotopyEquivalence e


section Cover
open CategoryTheory P202.Topology

variable {E B F : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

/-- A retraction onto a model fiber over a contractible patch suffices when
its restriction to each actual fiber is a weak equivalence. -/
theorem retract_patch (q : C(E,B)) (b₀ : B)
    (H : (ContinuousMap.id B).Homotopy (ContinuousMap.const _ b₀))
    (r : C(E,F)) (j : C(F,E)) (hj : Function.LeftInverse r j)
    (L : (ContinuousMap.id E).Homotopy (j.comp r))
    (h : ∀ y : B, IsWeakHomotopyEquivalence
      (⟨fun z : StrictFiber q y => r z.val,r.continuous.comp continuous_subtype_val⟩ :
        C(StrictFiber q y,F))) : IsQuasifibration q := by
  let p := ContinuousMap.const F ()
  let c := ContinuousMap.const B ()
  have sq : CommSq (TopCat.ofHom r) (TopCat.ofHom q) (TopCat.ofHom p) (TopCat.ofHom c) :=
    ⟨rfl⟩
  have hp : HasHomotopyLifting p := by
    intro T _ f _ _
    exact ⟨⟨fun z => f z.2,f.continuous.comp continuous_snd⟩,fun _ => rfl,fun _ _ => rfl⟩
  apply isQuasifibration_of_weakEquivalenceSquare sq
    ((whiteheadCompatibility _).mpr (weakHomotopyEquivalence_of_deformation r j hj L))
    ((whiteheadCompatibility _).mpr (weakHomotopyEquivalence_of_deformation c
      (ContinuousMap.const Unit b₀) (fun _ => rfl) H)) _
    (isQuasifibration_of_hasHomotopyLifting p hp)
  intro y
  let e : StrictFiber p () ≃ₜ F :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact (whiteheadCompatibility _).mpr (weakHomotopyEquivalence_of_comp _ _
    (homeomorph_weakHomotopyEquivalence e) (h y))

theorem trivial_patch (q : C(E,B)) (V : Set B) (e : ↥(q ⁻¹' V) ≃ₜ F × ↥V)
    (he : ∀ x, (e x).2.val = q x.val) {W : Set B} (hw : W ⊆ V) :
    IsQuasifibration (restrictProjection q W) := by
  apply isQuasifibration_of_hasHomotopyLifting
  intro T _ g H hg
  let a : C(T,↥(q ⁻¹' V)) := ⟨fun t => ⟨(g t).val,hw (g t).property⟩,
    g.continuous.subtype_val.subtype_mk _⟩
  let d : C(I × T,↥V) := ⟨fun z => ⟨(H z).val,hw (H z).property⟩,
    H.continuous.subtype_val.subtype_mk _⟩
  let u : C(I × T,↥(q ⁻¹' V)) :=
    ⟨fun z => e.symm ((e (a z.2)).1,d z), e.symm.continuous.comp
      (((e.continuous.comp (a.continuous.comp continuous_snd)).fst).prodMk d.continuous)⟩
  have hu (z) : q (u z).val = (H z).val := by
    rw [← he]
    simp only [u,ContinuousMap.coe_mk,e.apply_symm_apply]
    rfl
  refine ⟨⟨fun z => ⟨(u z).val,show q (u z).val ∈ W from (hu z).symm ▸ (H z).property⟩,
    u.continuous.subtype_val.subtype_mk _⟩,?_,fun t x => Subtype.ext (hu (t,x))⟩
  intro x
  have eq : d (0,x) = (e (a x)).2 := Subtype.ext
    ((congrArg Subtype.val (hg x)).symm.trans (he (a x)).symm)
  apply Subtype.ext
  change (e.symm ((e (a x)).1,d (0,x))).val = (a x).val
  rw [eq,Prod.mk.eta,e.symm_apply_apply]

end Cover

/-- Cover the sphere by a neighborhood retracting to the pole and the
complement of the pole. Only the first patch needs a fiberwise comparison. -/
theorem cover_comparison (U : Set (Target k)) (ho : IsOpen U) (hb : b ∈ U)
    (H : (ContinuousMap.id ↥U).Homotopy (ContinuousMap.const _ ⟨b,hb⟩))
    (r : C(↥(endpoint M ⁻¹' U),JamesLimit M)) (j : C(JamesLimit M,↥(endpoint M ⁻¹' U)))
    (hj : Function.LeftInverse r j)
    (L : (ContinuousMap.id _).Homotopy (j.comp r))
    (hr : ∀ y : ↥U, IsWeakHomotopyEquivalence
      (⟨fun z : StrictFiber (restrictProjection (endpoint M) U) y => r z.val,
        r.continuous.comp continuous_subtype_val⟩ :
        C(StrictFiber (restrictProjection (endpoint M) U) y,JamesLimit M)))
    (e : ↥(endpoint M ⁻¹' {b}ᶜ) ≃ₜ JamesLimit M × ↥({b}ᶜ : Set (Target k)))
    (he : ∀ x, (e x).2.val = endpoint M x.val) :
    IsWeakHomotopyEquivalence (Union.compare M.run) := by
  apply comparison
  apply KTheoryFoundations.Homotopy.isQuasifibration_of_openCover (endpoint M) U {b}ᶜ
    ho isClosed_singleton.isOpen_compl
  · apply Set.eq_univ_of_forall
    intro y
    rcases eq_or_ne y b with rfl|h
    · exact Or.inl hb
    · exact Or.inr h
  · exact retract_patch _ _ H r j hj L hr
  · exact trivial_patch _ _ e he (Set.Subset.refl _)
  · exact trivial_patch _ _ e he Set.inter_subset_right


open scoped Classical
abbrev Letter (k : ℕ) := OnePoint (Coord k)
abbrev Params (k : ℕ) := I × Letter k
abbrev Tuple (k i : ℕ) := Fin i → Letter k

def letters {i : ℕ} : James (Coord k) i → List (Letter k) :=
  Quot.lift reduceWord (fun _ _ h => h)

theorem extend_letters {i j : ℕ} (ij : i ≤ j) (a : James (Coord k) i) :
    ∃ c : James (Coord k) j, M.run j c = M.run i a ∧ letters c = letters a := by
  induction ij with
  | refl => exact ⟨a,rfl,rfl⟩
  | @step j _ ih =>
    obtain ⟨c,hc,ec⟩ := ih
    induction c using Quot.inductionOn with
    | _ x =>
      refine ⟨_,(M.compatible j x).trans hc,Eq.trans ?_ ec⟩
      change reduceWord (Fin.cons ∞ x) = reduceWord x
      simp [reduceWord,List.ofFn_succ]

theorem same_letters {i j : ℕ} {a : James (Coord k) i} {c : James (Coord k) j}
    (h : M.run i a = M.run j c) : letters a = letters c := by
  obtain ⟨u,hu,eu⟩ := extend_letters M (le_max_left i j) a
  obtain ⟨v,hv,ev⟩ := extend_letters M (le_max_right i j) c
  rw [← eu,← ev,(M.embedding _).injective (hu.trans (h.trans hv.symm))]

def word (z : JamesLimit M) := letters (Classical.choose (Classical.choose_spec z.mem))

theorem word_eq (z : JamesLimit M) {i : ℕ} {a : James (Coord k) i}
    (h : M.run i a = z.val) : word M z = letters a :=
  same_letters M ((Classical.choose_spec (Classical.choose_spec z.mem)).trans h.symm)

def tupleMap (i : ℕ) : C(Tuple k i,JamesLimit M) :=
  (Union.incl M.run i).comp ⟨Quot.mk _,continuous_quot_mk⟩

theorem word_tuple {i} (x : Tuple k i) : word M (tupleMap M i x) = reduceWord x :=
  word_eq M _ (a := Quot.mk _ x) rfl

theorem word_run (z : JamesLimit M) (t : I) :
    z.val t = M.axis (traceWord M.weight (word M z) (t.val * duration M.weight (word M z))) := by
  obtain ⟨i,a,h⟩ := z.mem
  rw [word_eq M z h,← h]
  induction a using Quot.inductionOn with
  | _ x => exact M.formula i x t

theorem nonneg (x : Letter k) : 0 ≤ M.weight x := by
  by_cases h : x = ∞
  · rw [h,M.zero]
  · exact (M.pos x h).le

theorem dur_nonneg (l : List (Letter k)) : 0 ≤ duration M.weight l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact add_nonneg (nonneg M x) ih

theorem dur_add (l m : List (Letter k)) :
    duration M.weight (l ++ m) = duration M.weight l + duration M.weight m := by
  induction l with
  | nil => simp [duration]
  | cons x l ih => simp only [List.cons_append,duration,ih,add_assoc]

theorem dur_cont {Y : Type} [TopologicalSpace Y] {i : ℕ}
    (x : Y → Tuple k i) (h : Continuous x) :
    Continuous (fun y => duration M.weight (reduceWord (x y))) := by
  have e (l : List (Letter k)) :
      duration M.weight (l.filter fun a => decide (a ≠ ∞)) = duration M.weight l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a = ∞
      · simp [ha,duration,M.zero]; simpa using ih
      · simp [ha,duration]; simpa using ih
  simp only [reduceWord,e]
  induction i with
  | zero => simp only [List.ofFn_zero,duration]; exact continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ,duration]
    exact (M.weight.continuous.comp ((continuous_apply _).comp h)).add
      (ih _ (continuous_pi fun _ => (continuous_apply _).comp h))

theorem ratio {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (t : I) :
    ∃ s : I, s.val * (d+c) = d+t.val*c := by
  rcases (add_nonneg hd hc).eq_or_lt with h|h
  · exact ⟨0,by rw [show d = 0 by linarith,show c = 0 by linarith]; ring⟩
  exact ⟨⟨_,div_nonneg (add_nonneg hd (mul_nonneg t.property.1 hc)) h.le,
    (div_le_one h).mpr (add_le_add_right (mul_le_of_le_one_left hc t.property.2) _)⟩,
    div_mul_cancel₀ _ h.ne'⟩

def pointAt (z : JamesLimit M × Params k) (u : I) :=
  M.axis (traceWord M.weight (word M z.1 ++ [z.2.2])
    (u.val * (duration M.weight (word M z.1) + z.2.1.val * M.weight z.2.2)))

def push {i : ℕ} (x : Tuple k i) (a : Letter k) : Tuple k (i+1) := Fin.snoc x a

theorem push_word {i} (x : Tuple k i) (a : Letter k) :
    reduceWord (push x a) = reduceWord x ++ (if a = ∞ then [] else [a]) := by
  unfold push reduceWord
  rw [List.ofFn_succ_last,List.filter_append]
  by_cases h : a = ∞ <;> simp [h]

theorem trace_inf (l : List (Letter k)) (r : ℝ) :
    traceWord M.weight (l ++ [∞]) r = traceWord M.weight l r := by
  induction l generalizing r with
  | nil =>
    rw [List.nil_append,traceWord,traceWord,dite_eq_right (fun h => by rw [M.zero] at h; exact h.1.not_ge h.2.le)]
    rfl
  | cons x l ih => simp only [List.cons_append,traceWord,ih]

theorem push_eval {i} (x : Tuple k i) (p : Params k) (s : I)
    (hs : s.val * (duration M.weight (reduceWord x) + M.weight p.2) =
      duration M.weight (reduceWord x) + p.1.val * M.weight p.2) (u : I) :
    segment M (i+1) (Quot.mk _ (push x p.2),s) u = pointAt M (tupleMap M i x,p) u := by
  change M.run (i+1) (Quot.mk _ (push x p.2)) (s*u) = _
  unfold pointAt
  dsimp only
  rw [M.formula,push_word,word_tuple,← hs]
  have mul : (s*u).val = u.val*s.val := mul_comm _ _
  rw [mul,mul_assoc]
  by_cases hp : p.2 = ∞
  · simp only [hp,ite_true,List.append_nil,M.zero,add_zero,trace_inf]
  · simp only [hp,ite_false,dur_add,duration,add_zero]



theorem tuples_cover (z : JamesLimit M) : ∃ i, ∃ x, tupleMap M i x = z := by
  obtain ⟨i,a,ha⟩ := z.mem
  induction a using Quot.inductionOn with
  | _ x => exact ⟨i,x,val_injective (f := M.run) ha⟩

theorem exists_append (z : JamesLimit M × Params k) :
    ∃ y : Total M, ∀ u, y.val u = pointAt M z u := by
  rcases z with ⟨w,p⟩
  obtain ⟨i,x,rfl⟩ := tuples_cover M w
  obtain ⟨s,hs⟩ := ratio (dur_nonneg M (reduceWord x)) (nonneg M p.2) p.1
  exact ⟨Union.stage (segment M) (i+1) (Quot.mk _ (push x p.2),s),push_eval M x p s hs⟩

def appendPart (z : JamesLimit M × Params k) := (exists_append M z).choose

theorem app_eval (z : JamesLimit M × Params k) (u : I) :
    (appendPart M z).val u = pointAt M z u := (exists_append M z).choose_spec u

theorem append_tuple_cont (i : ℕ) :
    Continuous (fun z : Tuple k i × Params k => appendPart M (tupleMap M i z.1,z.2)) := by
  let Y := Tuple k i × Params k
  let d : Y × I → ℝ := fun z => duration M.weight (reduceWord z.1.1)
  let c : Y × I → ℝ := fun z => M.weight z.1.2.2
  let S : Set (Y × I) := {z | z.2.val * (d z + c z) = d z + z.1.2.1.val * c z}
  have hd : Continuous d := dur_cont M _ continuous_fst.fst
  have hc : Continuous c := M.weight.continuous.comp continuous_fst.snd.snd
  have hs : IsClosed S := isClosed_eq (continuous_snd.subtype_val.mul (hd.add hc))
    (hd.add (continuous_fst.snd.fst.subtype_val.mul hc))
  let pr : ↥S → Y := fun z => z.val.1
  have hq : Topology.IsQuotientMap pr := by
    have cl : IsClosedMap pr := isClosedMap_fst_of_compactSpace.comp hs.isClosedEmbedding_subtypeVal.isClosedMap
    apply cl.isQuotientMap continuous_subtype_val.fst
    intro z
    obtain ⟨s,h⟩ := ratio (dur_nonneg M (reduceWord z.1)) (nonneg M z.2.2) z.2.1
    exact ⟨⟨(z,s),h⟩,rfl⟩
  apply hq.continuous_iff.mpr
  let f : ↥S → Tuple k (i+1) := fun z => push z.val.1.1 z.val.1.2.2
  have cf : Continuous f := by
    apply continuous_pi
    intro a
    cases a using Fin.lastCases with
    | last => simpa [f,push] using (show Continuous (fun z : ↥S => z.val) from continuous_subtype_val).fst.snd.snd
    | cast j =>
      simpa [f,push,Function.comp_def] using
        (continuous_apply j).comp (show Continuous (fun z : ↥S => z.val) from continuous_subtype_val).fst.fst
  let g : ↥S → James (Coord k) (i+1) × I := fun z => (Quot.mk _ (f z),z.val.2)
  have cg : Continuous g := (continuous_quot_mk.comp cf).prodMk continuous_subtype_val.snd
  convert (Union.incl (segment M) (i+1)).continuous.comp cg using 1
  funext z
  apply val_injective (f := segment M)
  change (appendPart M _).val = segment M (i+1) (g z)
  ext u : 1
  exact (app_eval M _ u).trans (push_eval M z.val.1.1 z.val.1.2 z.val.2 z.property u).symm




theorem continuous_along {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (f : A × B → C) (g : D → A)
    (hf : Continuous (fun z : D × B => f (g z.1,z.2))) (x : D) :
    Continuous (fun y => f (g x,y)) :=
  hf.comp (f := fun y => (x,y)) (continuous_const.prodMk continuous_id)

theorem append_cont : Continuous (appendPart M) := by
  have h (w : JamesLimit M) : Continuous (fun p => appendPart M (w,p)) := by
    obtain ⟨i,x,rfl⟩ := tuples_cover M w
    exact continuous_along (appendPart M) (tupleMap M i) (append_tuple_cont M i) x
  let g : JamesLimit M → C(Params k,Total M) := fun w => ⟨_,h w⟩
  have cg : Continuous g := by
    apply from_stage
    intro i
    apply (isQuotientMap_quot_mk (r := @sameWord (Coord k) i)).continuous_iff.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact append_tuple_cont M i
  exact (cg.comp continuous_fst).eval continuous_snd

theorem trace_left (l m : List (Letter k)) {r : ℝ} (hr : r ≤ duration M.weight l) :
    traceWord M.weight (l ++ m) r = traceWord M.weight l r := by
  induction l generalizing r with
  | nil =>
    rw [List.nil_append]
    induction m generalizing r with
    | nil => rfl
    | cons a m ih =>
      rw [traceWord,traceWord,dite_eq_right (fun h => (show r ≤ 0 from hr).not_gt h.1)]
      exact ih ((sub_le_self _ (nonneg M a)).trans hr)
  | cons a l ih =>
    rw [duration] at hr
    simp only [List.cons_append,traceWord,ih (sub_le_iff_le_add'.mpr hr)]

theorem trace_right (l m : List (Letter k)) {r : ℝ} (hr : 0 ≤ r) :
    traceWord M.weight (l ++ m) (duration M.weight l + r) = traceWord M.weight m r := by
  induction l with
  | nil => simp [duration]
  | cons a l ih =>
    rw [List.cons_append,duration,add_assoc,traceWord,
      dite_eq_right (fun h => (le_add_of_nonneg_right (add_nonneg (dur_nonneg M l) hr)).not_gt h.2),
      add_sub_cancel_left,ih]

def meridian : C(Params k,Target k) :=
  ⟨_,M.axis.continuous.comp (continuous_suspMk (compactify (Coord k)))⟩

def edge (p : Params k) := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞

theorem mer_eq (p q : Params k) :
    meridian M p = meridian M q ↔ p = q ∨ edge p ∧ edge q :=
  M.axis.injective.eq_iff.trans (collapseRel_eq_iff (S := edge) p q)

theorem mer_pole (p : Params k) : meridian M p = b ↔ edge p := by
  have he : meridian M (0,∞) = b := M.pole
  refine (show meridian M p = b ↔ meridian M p = meridian M (0,∞) from
    ⟨fun h => h.trans he.symm,fun h => h.trans he⟩).trans ?_
  rw [mer_eq]
  exact
    ⟨fun h => h.elim (fun e => e.symm ▸ (show edge (k := k) (0,∞) from Or.inl rfl)) And.left,
      fun h => Or.inr ⟨h,Or.inl rfl⟩⟩

theorem mer_trace (p : Params k) :
    M.axis (traceWord M.weight [p.2] (p.1.val * M.weight p.2)) = meridian M p := by
  rw [traceWord]
  split
  next h =>
    apply congrArg M.axis
    exact congrArg (fun t => suspMk (compactify (Coord k)) t p.2)
      (Subtype.ext (mul_div_cancel_right₀ _ (h.1.trans h.2).ne'))
  next h =>
    refine M.pole.trans ((mer_pole M p).mpr ?_).symm
    by_contra hn
    unfold edge at hn
    push Not at hn
    have h0 := lt_of_le_of_ne p.1.property.1 (fun e => hn.1 (Subtype.ext e.symm))
    have h1 := lt_of_le_of_ne p.1.property.2 (fun e => hn.2.1 (Subtype.ext e))
    exact h ⟨mul_pos h0 (M.pos _ hn.2.2),mul_lt_of_lt_one_left (M.pos _ hn.2.2) h1⟩

theorem app_end (w : JamesLimit M) (p : Params k) :
    endpoint M (appendPart M (w,p)) = meridian M p := by
  change (appendPart M (w,p)).val 1 = _
  rw [app_eval,pointAt]
  dsimp only
  rw [show (1 : I).val = 1 from rfl,one_mul,
    trace_right M _ _ (mul_nonneg p.1.property.1 (nonneg M p.2)),mer_trace]

def len (w : JamesLimit M) := duration M.weight (word M w)

theorem app_start (w : JamesLimit M) (p : Params k) (s : I)
    (hs : s.val * (len M w + p.1.val * M.weight p.2) = len M w) :
    cut M (appendPart M (w,p)) s = full M w := by
  apply val_injective (f := segment M)
  change (cut M _ _).val = (full M w).val
  ext u : 1
  change (appendPart M (w,p)).val (s*u) = w.val u
  rw [app_eval,pointAt,word_run]
  change M.axis (traceWord M.weight _ ((s.val*u.val)*(len M w + p.1.val*M.weight p.2))) = _
  rw [mul_comm s.val,mul_assoc,hs,len,trace_left M _ _ (mul_le_of_le_one_left (dur_nonneg M _) u.property.2)]

theorem app_zero (w : JamesLimit M) (p : Params k) (h : p.1 = 0 ∨ p.2 = ∞) :
    appendPart M (w,p) = full M w := by
  have hz : p.1.val * M.weight p.2 = 0 := by
    rcases h with h|h
    · rw [h]; exact zero_mul _
    · rw [h,M.zero,mul_zero]
  refine Eq.trans ?_ (app_start M w p 1 (by rw [hz,add_zero]; exact one_mul _))
  apply val_injective (f := segment M)
  change (appendPart M _).val = (cut M _ _).val
  ext u : 1
  change (appendPart M _).val u = (appendPart M (w,p)).val (1*u)
  rw [one_mul]



theorem recover (w : JamesLimit M) (p : Params k) (hn : ¬edge p) :
    ∃ s : I, cut M (appendPart M (w,p)) s = full M w ∧
      ∀ t : I, (appendPart M (w,p)).val t = b → t ≤ s := by
  unfold edge at hn
  push Not at hn
  have hd : 0 ≤ len M w := dur_nonneg M _
  have hw := M.pos _ hn.2.2
  have ht := lt_of_le_of_ne p.1.property.1 (fun h => hn.1 (Subtype.ext h.symm))
  have ht' := lt_of_le_of_ne p.1.property.2 (fun h => hn.2.1 (Subtype.ext h))
  let D := len M w + p.1.val * M.weight p.2
  have hD : 0 < D := add_pos_of_nonneg_of_pos hd (mul_pos ht hw)
  let s : I := ⟨len M w / D,div_nonneg hd hD.le,
    (div_le_one hD).mpr (le_add_of_nonneg_right (mul_pos ht hw).le)⟩
  have hs : s.val * D = len M w := div_mul_cancel₀ _ hD.ne'
  refine ⟨s,app_start M w p s hs,?_⟩
  intro t e
  by_contra! h
  have h0 : 0 < t.val * D - len M w :=
    sub_pos.mpr (hs ▸ (mul_lt_mul_of_pos_right (show s.val < t.val from h) hD))
  have h1 : t.val * D - len M w < M.weight p.2 := by
    apply sub_lt_iff_lt_add'.mpr
    exact (mul_le_of_le_one_left hD.le t.property.2).trans_lt
      (add_lt_add_right (mul_lt_of_lt_one_left hw ht') _)
  let u : I := ⟨_,(div_pos h0 hw).le,((div_lt_one hw).mpr h1).le⟩
  have eq : meridian M (u,p.2) = b := by
    rw [← mer_trace]
    change M.axis (traceWord M.weight [p.2] ((t.val * D - len M w) / M.weight p.2 * M.weight p.2)) = _
    rw [div_mul_cancel₀ _ hw.ne',← trace_right M (word M w) _ h0.le]
    change M.axis (traceWord M.weight _ (len M w + (t.val * D - len M w))) = _
    rw [add_sub_cancel]
    exact (app_eval M (w,p) t).symm.trans e
  rcases (mer_pole M _).mp eq with e|e|e
  · exact (div_pos h0 hw).ne (congrArg Subtype.val e.symm)
  · exact ((div_lt_one hw).mpr h1).ne (congrArg Subtype.val e)
  · exact hn.2.2 e

theorem unique_append {w v : JamesLimit M} {p q : Params k}
    (hp : ¬edge p) (h : appendPart M (w,p) = appendPart M (v,q)) :
    w = v ∧ p = q := by
  have eq := (mer_eq M p q).mp ((app_end M w p).symm.trans
    ((congrArg (endpoint M) h).trans (app_end M v q)))
  obtain rfl := eq.resolve_right fun e => hp e.1
  obtain ⟨s,hs,ms⟩ := recover M w p hp
  obtain ⟨t,ht,mt⟩ := recover M v p hp
  rw [h] at hs ms
  have hb (a : I) (x : JamesLimit M) (ha : cut M (appendPart M (v,p)) a = full M x) :
      (appendPart M (v,p)).val a = b := by
    have he := congrArg (endpoint M) ha
    change (appendPart M (v,p)).val (a*1) = x.val 1 at he
    rw [mul_one,Path.target] at he
    exact he
  have e := le_antisymm (mt s (hb s w hs)) (ms t (hb t v ht))
  subst t
  exact ⟨full_inj M (hs.symm.trans ht),rfl⟩



theorem split_at (l : List (Letter k)) (hl : ∀ x ∈ l, x ≠ ∞)
    {d : ℝ} (hd : 0 ≤ d) (he : d ≤ duration M.weight l) :
    ∃ (m : List (Letter k)) (p : Params k), m.length ≤ l.length ∧
      (∀ x ∈ m, x ≠ ∞) ∧ duration M.weight m + p.1.val * M.weight p.2 = d ∧
      ∀ r ≤ d, traceWord M.weight l r = traceWord M.weight (m ++ [p.2]) r := by
  induction l generalizing d with
  | nil =>
    have e : d = 0 := le_antisymm he hd
    exact ⟨[],(0,∞),le_rfl,hl,by simp [duration,e],fun r hr => (trace_inf M [] r).symm⟩
  | cons x l ih =>
    have hx := M.pos x (hl x (.head _))
    rcases le_total d (M.weight x) with h|h
    · let u : I := ⟨d / M.weight x,div_nonneg hd hx.le,(div_le_one hx).mpr h⟩
      refine ⟨[],(u,x),Nat.zero_le _,by simp,zero_add _ |>.trans (div_mul_cancel₀ _ hx.ne'),?_⟩
      intro r hr
      exact trace_left M [x] l (by simpa [duration] using hr.trans h)
    · rw [duration] at he
      obtain ⟨m,p,hm,hn,ht,hr⟩ := ih (fun y hy => hl y (.tail x hy))
        (sub_nonneg.mpr h) (sub_le_iff_le_add'.mpr he)
      refine ⟨x::m,p,Nat.succ_le_succ hm,?_,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hl y (.head _)
        · exact hn y hy
      · rw [duration,add_assoc,ht,add_sub_cancel]
      · intro r hrd
        simp only [List.cons_append,traceWord,hr _ (sub_le_sub_right hrd _)]

theorem segment_rep (i : ℕ) (z : James (Coord k) i × I) :
    ∃ a : James (Coord k) i, ∃ p : Params k,
      appendPart M (Union.incl M.run i a,p) = Union.stage (segment M) i z := by
  rcases z with ⟨a,s⟩
  induction a using Quot.inductionOn with
  | _ x =>
    let l := reduceWord x
    have hl : ∀ y ∈ l, y ≠ ∞ := fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2
    obtain ⟨m,p,hm,hn,ht,he⟩ := split_at M l hl
      (mul_nonneg s.property.1 (dur_nonneg M l))
      (mul_le_of_le_one_left (dur_nonneg M l) s.property.2)
    have hi : m.length ≤ i := hm.trans (by
      unfold l reduceWord
      simpa using List.length_filter_le (fun a : Letter k => decide (a ≠ ∞)) (List.ofFn x))
    obtain ⟨a,_,ha⟩ := extend_letters M hi (Quot.mk _ m.get)
    have red : word M (Union.incl M.run i a) = m := by
      refine (word_eq M _ (a := a) rfl).trans (ha.trans ?_)
      change reduceWord m.get = m
      rw [reduceWord,List.ofFn_get]
      exact List.filter_eq_self.mpr fun y hy => decide_eq_true (hn y hy)
    refine ⟨a,p,?_⟩
    apply val_injective (f := segment M)
    change (appendPart M _).val = segment M i _
    ext u : 1
    change (appendPart M _).val u = M.run i (Quot.mk _ x) (s*u)
    rw [app_eval,pointAt,M.formula]
    dsimp only
    rw [red,ht]
    have e : (s*u).val * duration M.weight l = u.val * (s.val * duration M.weight l) :=
      (congrArg (· * duration M.weight l) (mul_comm s.val u.val)).trans (mul_assoc _ _ _)
    rw [show reduceWord x = l from rfl,e]
    exact congrArg M.axis (he _ (mul_le_of_le_one_left
      (mul_nonneg s.property.1 (dur_nonneg M l)) u.property.2)).symm

theorem append_quotient : Topology.IsQuotientMap (appendPart M) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  constructor
  · intro z
    obtain ⟨i,a,h⟩ := z.mem
    obtain ⟨w,p,e⟩ := segment_rep M i a
    exact ⟨_,e.trans (val_injective (f := segment M) h)⟩
  intro S
  refine ⟨fun h => h.preimage (append_cont M),?_⟩
  intro h
  rw [← isOpen_compl_iff]
  intro i
  let f : C(James (Coord k) i × Params k,JamesLimit M × Params k) :=
    ⟨fun z => (Union.incl M.run i z.1,z.2),
      ((Union.incl M.run i).continuous.comp continuous_fst).prodMk continuous_snd⟩
  let g := Union.compare (segment M) ∘ appendPart M ∘ f
  have cg : Continuous g := (Union.compare _).continuous.comp ((append_cont M).comp f.continuous)
  let T := g '' (f ⁻¹' (appendPart M ⁻¹' S))
  have hc : IsClosed T := ((h.preimage f.continuous).isCompact.image cg).isClosed
  have eq : Union.stage (segment M) i ⁻¹' S = segment M i ⁻¹' T := by
    ext a
    obtain ⟨w,p,e⟩ := segment_rep M i a
    constructor
    · intro ha
      exact ⟨(w,p),show appendPart M (Union.incl M.run i w,p) ∈ S by rw [e]; exact ha,congrArg (Union.compare _) e⟩
    · rintro ⟨z,hz,ez⟩
      have ea : appendPart M (f z) = Union.stage (segment M) i a := val_injective (f := segment M) ez
      exact show Union.stage (segment M) i a ∈ S from ea ▸ (show appendPart M (f z) ∈ S from hz)
  rw [Set.preimage_compl,eq]
  exact (hc.preimage (segment M i).continuous).isOpen_compl



theorem mer_quotient : Topology.IsQuotientMap (meridian M) :=
  M.axis.isQuotientMap.comp (show Topology.IsQuotientMap
    (fun p : Params k => suspMk (compactify (Coord k)) p.1 p.2) from
      isQuotientMap_quot_mk (r := collapseRel edge))

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem descend (f : X → Y) (hf : Topology.IsQuotientMap f) (g : X → Z)
    (hg : Continuous g) (h : ∀ x y, f x = f y → g x = g y) :
    ∃ u : C(Y,Z), ∀ x, u (f x) = g x := by
  choose s hs using hf.surjective
  have e (x) : g (s (f x)) = g x := h _ _ (hs _)
  refine ⟨⟨g ∘ s,hf.continuous_iff.mpr ?_⟩,e⟩
  rwa [show (g ∘ s) ∘ f = g from funext e]

theorem section_open (f : X → Y) (hf : Topology.IsQuotientMap f)
    (U : Set Y) (hu : IsOpen U) (hi : ∀ x y, f x ∈ U → f x = f y → x = y) :
    ∃ a : C(↥U,X), ∀ y, f (a y) = y.val := by
  obtain ⟨a,ha⟩ := descend _ (hf.restrictPreimage_isOpen hu) Subtype.val continuous_subtype_val
    (fun x y e => hi _ _ x.property (congrArg Subtype.val e))
  refine ⟨a,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := (hf.restrictPreimage_isOpen hu).surjective y
  rw [ha]
  rfl

end

theorem product_chart :
    ∃ e : ↥(endpoint M ⁻¹' {b}ᶜ) ≃ₜ JamesLimit M × ↥({b}ᶜ : Set (Target k)),
      (∀ z, (e z).2.val = endpoint M z.val) ∧
      ∀ (w : JamesLimit M) (p : Params k) (h : endpoint M (appendPart M (w,p)) ≠ b),
        (e ⟨appendPart M (w,p),h⟩).1 = w := by
  let V : Set (Target k) := {b}ᶜ
  let U := endpoint M ⁻¹' V
  have hv : IsOpen V := isClosed_singleton.isOpen_compl
  have hu := hv.preimage (endpoint M).continuous
  obtain ⟨a,ha⟩ := section_open _ (mer_quotient M) V hv (fun p q h e =>
    (mer_eq M p q).mp e |>.resolve_right fun he => h ((mer_pole M p).mpr he.1))
  obtain ⟨g,hg⟩ := section_open _ (append_quotient M) U hu (by
    rintro ⟨w,p⟩ ⟨v,q⟩ h e
    have hp : ¬edge p := fun he => h ((app_end M w p).trans ((mer_pole M p).mpr he))
    exact Prod.ext (unique_append M hp e).1 (unique_append M hp e).2)
  let f : ↥U → JamesLimit M × ↥V := fun z => ((g z).1,⟨endpoint M z.val,z.property⟩)
  have cf : Continuous f := g.continuous.fst.prodMk
    (((endpoint M).continuous.comp continuous_subtype_val).subtype_mk _)
  let j : JamesLimit M × ↥V → ↥U := fun z => ⟨appendPart M (z.1,a z.2),
    show endpoint M _ ∈ V by rw [app_end,ha]; exact z.2.property⟩
  have cj : Continuous j :=
    ((append_cont M).comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))).subtype_mk _
  have coord (z : ↥U) (w : JamesLimit M) (p : Params k) (e : appendPart M (w,p) = z.val) :
      (f z).1 = w := by
    have hp : ¬edge p := fun he => z.property
      ((congrArg (endpoint M) e.symm).trans ((app_end M w p).trans ((mer_pole M p).mpr he)))
    exact (unique_append M (v := (g z).1) (q := (g z).2) hp (e.trans (hg z).symm)).1.symm
  have left : Function.LeftInverse j f := by
    intro z
    have e : meridian M (g z).2 = endpoint M z.val :=
      (app_end M (g z).1 (g z).2).symm.trans (congrArg (endpoint M) (hg z))
    have eq : a (f z).2 = (g z).2 := ((mer_eq M _ _).mp ((ha (f z).2).trans e.symm)).resolve_right
      fun h => z.property (e.symm.trans ((mer_pole M _).mpr h.2))
    apply Subtype.ext
    change appendPart M ((g z).1,a (f z).2) = z.val
    rw [eq,Prod.mk.eta,hg]
  have right : Function.RightInverse j f := by
    intro z
    refine Prod.ext (coord _ _ (a z.2) rfl) (Subtype.ext ?_)
    exact (app_end M z.1 (a z.2)).trans (ha z.2)
  exact ⟨⟨⟨f,j,left,right⟩,cf,cj⟩,fun _ => rfl,fun w p h => coord _ w p rfl⟩



theorem letter_cell (hc : cells) (hk : 1 ≤ k) :
    ∃ a : C(Disk (1*(2*k)),Letter k), Function.Surjective a ∧
      (∀ x, a x = ∞ ↔ rim x) ∧ (∀ x y, ¬rim x → a x = a y → x = y) ∧ a 0 = ∞ := by
  obtain ⟨a,ha,hr,hi,h0⟩ := hc k 1 hk zero_lt_one
  have rep (x : Tuple k 1) : reduceWord x = if x 0 = ∞ then [] else [x 0] := by
    by_cases e : x 0 = ∞ <;> simp [reduceWord,List.ofFn_succ,e]
  have same (x y : Tuple k 1) (h : sameWord x y) : x 0 = y 0 := by
    unfold sameWord at h
    rw [rep,rep] at h
    split at h <;> split at h
    · exact Eq.trans (show x 0 = ∞ by assumption) (by symm; assumption)
    · contradiction
    · contradiction
    · exact (List.cons.inj h).1
  let g : C(James (Coord k) 1,Letter k) :=
    ⟨Quot.lift (fun x => x 0) same,continuous_quot_lift _ (continuous_apply _)⟩
  have inj : Function.Injective g := by
    intro u v
    induction u using Quot.inductionOn with
    | _ x =>
      induction v using Quot.inductionOn with
      | _ y =>
        intro e
        apply congrArg (Quot.mk _)
        funext j
        rw [Subsingleton.elim j 0]
        exact e
  have pole (u : James (Coord k) 1) : g u = ∞ ↔ wordLength u ≠ 1 := by
    induction u using Quot.inductionOn with
    | _ x =>
      change x 0 = ∞ ↔ (reduceWord x).length ≠ 1
      rw [rep]
      split <;> simp [*]
  refine ⟨g.comp a,?_,fun x => (pole _).trans (hr x),fun x y h e => hi x y h (inj e),?_⟩
  · intro x
    obtain ⟨z,hz⟩ := ha (Quot.mk _ (fun _ => x))
    exact ⟨z,congrArg g hz⟩
  · exact congrArg g h0

theorem characteristic (hc : cells) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (d : C(Disk n,Params k)), Function.Surjective d ∧
      (∀ x, edge (d x) ↔ rim x) ∧ (∀ x y, ¬rim x → d x = d y → x = y) ∧
      ∀ a : Letter k, Joined ∞ a := by
  obtain ⟨a,ha,hr,hi,h0⟩ := letter_cell hc hk
  let n := 1*(2*k)
  let d : C(Disk (n+1),Params k) :=
    ⟨fun x => (x 0,a (fun j => x j.succ)),
      (continuous_apply _).prodMk (a.continuous.comp (continuous_pi fun _ => continuous_apply _))⟩
  refine ⟨n+1,d,?_,?_,?_,?_⟩
  · rintro ⟨t,x⟩
    obtain ⟨v,rfl⟩ := ha x
    exact ⟨Fin.cons t v,by simp [d]⟩
  · intro x
    change x 0 = 0 ∨ x 0 = 1 ∨ a (fun j => x j.succ) = ∞ ↔ _
    rw [hr]
    constructor
    · rintro (h|h|⟨i,h⟩)
      · exact ⟨0,Or.inl h⟩
      · exact ⟨0,Or.inr h⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      cases i using Fin.cases with
      | zero => exact h.imp_right Or.inl
      | succ j => exact Or.inr (Or.inr ⟨j,h⟩)
  · intro x y hx e
    have eq : (fun j : Fin n => x j.succ) = fun j => y j.succ :=
      hi _ _ (fun ⟨j,h⟩ => hx ⟨j.succ,h⟩) (congrArg Prod.snd e)
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.fst e
    | succ j => exact congrFun eq j
  · intro x
    obtain ⟨v,rfl⟩ := ha x
    exact ⟨⟨⟨fun t => a (fun i => t*v i), a.continuous.comp
      (continuous_pi fun _ => continuous_id.mul continuous_const)⟩,
      by simp; exact h0, by simp⟩⟩

section Radial
variable {n : ℕ}

def vec (x : Disk n) : Fin n → ℝ := fun i => 2*(x i).val - 1

theorem vec_cont : Continuous (vec (n := n)) := by
  unfold vec
  fun_prop

theorem vec_le (x : Disk n) : ‖vec x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  unfold vec
  constructor <;> linarith [(x i).property.1,(x i).property.2]

theorem vec_rim (x : Disk n) : rim x ↔ ‖vec x‖ = 1 := by
  rw [← not_iff_not,show (¬‖vec x‖ = 1) ↔ ‖vec x‖ < 1 from ⟨fun h => lt_of_le_of_ne (vec_le x) h,fun h => h.ne⟩,
    pi_norm_lt_iff (show (0:ℝ)<1 by norm_num)]
  unfold rim
  push Not
  apply forall_congr'
  intro i
  rw [Real.norm_eq_abs,abs_lt]
  change _ ↔ -1 < 2*(x i).val - 1 ∧ 2*(x i).val - 1 < 1
  constructor
  · rintro ⟨h,g⟩
    have h0 := lt_of_le_of_ne (x i).property.1 (fun e => h (Subtype.ext e.symm))
    have h1 := lt_of_le_of_ne (x i).property.2 (fun e => g (Subtype.ext e))
    constructor <;> linarith
  · rintro ⟨h,g⟩
    constructor <;> intro e
    · rw [e] at h; norm_num at h
    · rw [e] at g; norm_num at g

def scale (t : I) (x : Disk n) : ℝ :=
  1 - t.val + t.val / max (1/2 : ℝ) ‖vec x‖

theorem scale_one (t : I) (x : Disk n) : 1 ≤ scale t x := by
  have h : 0 < max (1/2 : ℝ) ‖vec x‖ := lt_max_of_lt_left (by norm_num)
  have hs : max (1/2 : ℝ) ‖vec x‖ ≤ 1 := max_le (by norm_num) (vec_le x)
  unfold scale
  linarith [(le_div_iff₀ h).mpr (mul_le_of_le_one_right t.property.1 hs)]

theorem scale_bound (t : I) (x : Disk n) : scale t x * ‖vec x‖ ≤ 1 := by
  have h : 0 < max (1/2 : ℝ) ‖vec x‖ := lt_max_of_lt_left (by norm_num)
  unfold scale
  rw [add_mul]
  have he := mul_le_mul_of_nonneg_left (le_max_right (1/2 : ℝ) ‖vec x‖)
    (div_nonneg t.property.1 h.le)
  rw [div_mul_cancel₀ _ h.ne'] at he
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) (vec_le x)]

def expand (t : I) (x : Disk n) : Disk n := fun i =>
  ⟨(scale t x * vec x i + 1)/2,by
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (vec x))).mp le_rfl i
    rw [Real.norm_eq_abs,abs_le] at h
    have hs := zero_le_one.trans (scale_one t x)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hs,
      mul_le_mul_of_nonneg_left h.2 hs,scale_bound t x]⟩

theorem expand_cont : Continuous (fun z : Disk n × I => expand z.2 z.1) := by
  have hv : Continuous (fun z : Disk n × I => vec z.1) := vec_cont.comp continuous_fst
  have hs : Continuous (fun z : Disk n × I => scale z.2 z.1) := by
    unfold scale
    exact (continuous_const.sub continuous_snd.subtype_val).add
      (continuous_snd.subtype_val.div (continuous_const.max hv.norm)
        (fun _ => (lt_max_of_lt_left (show (0:ℝ)<1/2 by norm_num)).ne'))
  apply continuous_pi
  intro i
  exact (((hs.mul ((continuous_apply i).comp hv)).add continuous_const).div_const _).subtype_mk _

theorem expand_norm (t : I) (x : Disk n) :
    ‖vec (expand t x)‖ = scale t x * ‖vec x‖ := by
  have e : vec (expand t x) = scale t x • vec x := by
    funext i
    change 2*((scale t x * vec x i + 1)/2)-1 = scale t x * vec x i
    ring
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (scale_one t x))]

theorem expand_fixed (t : I) (x : Disk n) (h : t = 0 ∨ rim x) : expand t x = x := by
  have hs : scale t x = 1 := by
    rcases h with rfl|h
    · simp [scale]
    · rw [scale,(vec_rim _).mp h,max_eq_right (by norm_num),div_one]
      ring
  funext i
  apply Subtype.ext
  change (scale t x * (2*(x i).val - 1) + 1)/2 = (x i).val
  rw [hs]
  ring

theorem expand_finish (x : Disk n) (h : 1/2 < ‖vec x‖) : rim (expand 1 x) := by
  rw [vec_rim,expand_norm,scale,max_eq_right h.le,show (1 : I).val = 1 from rfl,
    sub_self,zero_add,div_mul_cancel₀ _ (lt_trans (by norm_num) h).ne']

end Radial



theorem motion {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Topology.IsQuotientMap f)
    (v : X × I → X) (hv : Continuous v)
    (he : ∀ x y, f x = f y → ∀ t, f (v (x,t)) = f (v (y,t))) :
    ∃ H : C(Y × I,Y), ∀ x t, H (f x,t) = f (v (x,t)) := by
  let a : C(X × I,Y) := ⟨_,hf.continuous.comp hv⟩
  obtain ⟨u,hu⟩ := descend f hf a.curry a.curry.continuous
    (fun x y h => ContinuousMap.ext (he x y h))
  exact ⟨⟨fun z => u z.1 z.2,(u.continuous.comp continuous_fst).eval continuous_snd⟩,
    fun x t => DFunLike.congr_fun (hu x) t⟩

theorem patch_motion {X : Type} [TopologicalSpace X] (U : Set X) (H : C(X × I,X))
    (h : ∀ x ∈ U, ∀ t, H (x,t) ∈ U) (h0 : ∀ x, H (x,0) = x) (r : C(↥U,↥U))
    (hr : ∀ x : ↥U, H (x.val,1) = (r x).val) :
    Nonempty ((ContinuousMap.id _).Homotopy r) :=
  ⟨{ toFun := fun z => ⟨H (z.2.val,z.1),h _ z.2.property _⟩
     continuous_toFun := (H.continuous.comp
       (continuous_snd.subtype_val.prodMk continuous_fst)).subtype_mk _
     map_zero_left := fun x => Subtype.ext (h0 x.val)
     map_one_left := fun x => Subtype.ext (hr x) }⟩



section Fiber
open P202.Topology

def vmap (p : Params k) : C(JamesLimit M,Total M) :=
  ⟨fun w => appendPart M (w,p),(append_cont M).comp
    (f := fun w => (w,p)) (continuous_id.prodMk continuous_const)⟩

theorem range_vmap {p : Params k} (hp : ¬edge p) :
    Topology.IsEmbedding (vmap M p) ∧
    ∀ z : Total M, endpoint M z = meridian M p → ∃ w, vmap M p w = z := by
  obtain ⟨e,_,he⟩ := product_chart M
  have hn (w) : endpoint M (vmap M p w) ≠ b :=
    fun h => hp ((mer_pole M _).mp ((app_end M w p).symm.trans h))
  let u : JamesLimit M → ↥(endpoint M ⁻¹' {b}ᶜ) := fun w => ⟨vmap M p w,hn w⟩
  have cu : Continuous u := (vmap M p).continuous.subtype_mk _
  constructor
  · have emb : Topology.IsEmbedding u := by
      apply Topology.IsEmbedding.of_comp cu (continuous_fst.comp e.continuous)
      rw [show (Prod.fst ∘ e) ∘ u = id from funext fun w => he w p (hn w)]
      exact .id
    exact Topology.IsEmbedding.subtypeVal.comp emb
  · intro z hz
    obtain ⟨⟨w,q⟩,rfl⟩ := (append_quotient M).surjective z
    have eq : p = q := ((mer_eq M p q).mp (hz.symm.trans (app_end M w q))).resolve_right
      fun h => hp h.1
    exact ⟨w,by rw [eq]; rfl⟩

theorem translate (hj : ∀ a : Letter k, Joined ∞ a) (p : Params k) (hp : edge p)
    (f : C(JamesLimit M,JamesLimit M)) (hf : ∀ w, full M (f w) = appendPart M (w,p)) :
    IsWeakHomotopyEquivalence f := by
  have hid := homeomorph_weakHomotopyEquivalence (Homeomorph.refl (JamesLimit M))
  by_cases h : p.1 = 0 ∨ p.2 = ∞
  · have e : f = ContinuousMap.id _ := ContinuousMap.ext fun w =>
      full_inj M ((hf w).trans (app_zero M w p h))
    rw [e]
    exact hid
  have h1 : p.1 = 1 := (hp.resolve_left (fun e => h (.inl e))).resolve_right (fun e => h (.inr e))
  obtain ⟨γ⟩ := hj p.2
  obtain ⟨e,he⟩ := fiber_homeomorph M
  let g : I × JamesLimit M → StrictFiber (endpoint M) b := fun z =>
    ⟨appendPart M (z.2,(1,γ z.1)),(app_end M _ _).trans ((mer_pole M _).mpr (.inr (.inl rfl)))⟩
  have cg : Continuous g := ((append_cont M).comp
    (continuous_snd.prodMk (continuous_const.prodMk (γ.continuous.comp continuous_fst)))).subtype_mk _
  apply weakHomotopyEquivalence_of_homotopic (f := ContinuousMap.id _) _ hid
  refine ⟨{ toFun := e.symm ∘ g
            continuous_toFun := e.symm.continuous.comp cg
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro w
    apply e.symm_apply_eq.mpr
    rw [he]
    apply Subtype.ext
    change appendPart M (w,(1,γ 0)) = full M w
    exact app_zero M _ _ (.inr γ.source)
  · intro w
    apply e.symm_apply_eq.mpr
    rw [he]
    apply Subtype.ext
    change appendPart M (w,(1,γ 1)) = full M (f w)
    rw [hf,γ.target,← h1]

end Fiber



open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

theorem patch_test {U : Set (Target k)} (y : ↥U)
    (f : C(StrictFiber (restrictProjection (endpoint M) U) y, JamesLimit M))
    (a : C(JamesLimit M,Total M)) (ha : Topology.IsEmbedding a)
    (he : ∀ w, endpoint M (a w) = y.val)
    (hs : ∀ z, endpoint M z = y.val → ∃ w, a w = z)
    (hw : ∀ g : C(JamesLimit M,JamesLimit M),
      (∀ w (z : StrictFiber (restrictProjection (endpoint M) U) y), z.val.val = a w → g w = f z) → IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence f := by
  let j : C(JamesLimit M,StrictFiber (restrictProjection (endpoint M) U) y) :=
    ⟨fun w => ⟨⟨a w,show endpoint M (a w) ∈ U by rw [he]; exact y.property⟩,
      Subtype.ext (he w)⟩,(a.continuous.subtype_mk _).subtype_mk _⟩
  have emb : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp ha)
  have surj : Function.Surjective j := by
    intro z
    obtain ⟨w,h⟩ := hs z.val.val (congrArg Subtype.val z.property)
    exact ⟨w,Subtype.ext (Subtype.ext h)⟩
  apply weakHomotopyEquivalence_of_precomp j f
    (P202.Topology.homeomorph_weakHomotopyEquivalence (emb.toHomeomorphOfSurjective surj))
  exact hw _ fun w z h => congrArg f (show j w = z from Subtype.ext (Subtype.ext h.symm))



section Charts
variable {n : ℕ} (d : C(Disk n,Params k)) (hd : Function.Surjective d)
    (hr : ∀ x, edge (d x) ↔ rim x) (hi : ∀ x y, ¬rim x → d x = d y → x = y)

def sphereMap := (meridian M).comp d

include hd hr hi in
theorem base_motion :
    ∃ (U : Set (Target k)) (_ : IsOpen U) (_ : b ∈ U) (H : C(Target k × I,Target k)),
      (∀ x t, H (sphereMap M d x,t) = sphereMap M d (expand t x)) ∧
      (∀ y, H (y,0) = y) ∧ (∀ y ∈ U, ∀ t, H (y,t) ∈ U) ∧ (∀ y ∈ U, H (y,1) = b) := by
  let q := sphereMap M d
  have hq : Topology.IsQuotientMap q :=
    (mer_quotient M).comp (d.continuous.isProperMap.isClosedMap.isQuotientMap d.continuous hd)
  have pole (x) : q x = b ↔ rim x := (mer_pole M (d x)).trans (hr x)
  have eq (x y) (h : q x = q y) : x = y ∨ rim x ∧ rim y := by
    by_cases hx : rim x
    · exact Or.inr ⟨hx,(pole y).mp (h.symm.trans ((pole x).mpr hx))⟩
    exact Or.inl (hi _ _ hx (((mer_eq M _ _).mp h).resolve_right (fun e => hx ((hr x).mp e.1))))
  obtain ⟨H,hH⟩ := motion q hq _ expand_cont (by
    intro x y e t
    rcases eq x y e with rfl|⟨hx,hy⟩
    · rfl
    · rw [expand_fixed t x (.inr hx),expand_fixed t y (.inr hy),e])
  let S : Set (Disk n) := {x | ‖vec x‖ ≤ 1/2}
  let U := (q '' S)ᶜ
  have ho : IsOpen U :=
    (((show IsClosed S from isClosed_le vec_cont.norm continuous_const).isCompact.image
      q.continuous).isClosed).isOpen_compl
  have hu (x) : q x ∈ U ↔ 1/2 < ‖vec x‖ := by
    constructor
    · exact fun h => lt_of_not_ge fun hx => h ⟨x,hx,rfl⟩
    · rintro h ⟨y,hy,e⟩
      rcases eq y x e with rfl|⟨ey,_⟩
      · exact h.not_ge hy
      · exact (show ‖vec y‖ ≤ 1/2 from hy).not_gt (by rw [(vec_rim y).mp ey]; norm_num)
  have hb : b ∈ U := by
    obtain ⟨x,hx⟩ := hq.surjective b
    have hm := (hu x).mpr (by rw [(vec_rim x).mp ((pole x).mp hx)]; norm_num)
    exact hx ▸ hm
  refine ⟨U,ho,hb,H,hH,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    rw [hH,expand_fixed _ _ (.inl rfl)]
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    intro hy t
    rw [hH,hu,expand_norm]
    exact ((hu x).mp hy).trans_le (le_mul_of_one_le_left (norm_nonneg _) (scale_one _ _))
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    intro hy
    rw [hH,pole]
    exact expand_finish _ ((hu x).mp hy)

def diskMap : C(JamesLimit M × Disk n,Total M) :=
  ⟨_,(append_cont M).comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))⟩

include hd hr hi in
theorem total_motion :
    ∃ L : C(Total M × I,Total M),
      (∀ w x t, L (appendPart M (w,d x),t) = appendPart M (w,d (expand t x))) ∧
      (∀ z, L (z,0) = z) ∧ (∀ w t, L (full M w,t) = full M w) := by
  let q := diskMap M d
  have hq : Topology.IsQuotientMap q := by
    have hp : IsProperMap (Prod.map (id : JamesLimit M → JamesLimit M) d) :=
      isProperMap_id.prodMap d.continuous.isProperMap
    exact (append_quotient M).comp (hp.isClosedMap.isQuotientMap hp.continuous
      (Function.Surjective.prodMap Function.surjective_id hd))
  let v : (JamesLimit M × Disk n) × I → JamesLimit M × Disk n :=
    fun z => (z.1.1,expand z.2 z.1.2)
  have cv : Continuous v := continuous_fst.fst.prodMk
    (expand_cont.comp (continuous_fst.snd.prodMk continuous_snd))
  obtain ⟨L,hL⟩ := motion q hq v cv (by
    rintro ⟨w,x⟩ ⟨u,y⟩ e t
    change appendPart M (w,d (expand t x)) = appendPart M (u,d (expand t y))
    by_cases hx : rim x
    · have h : meridian M (d y) = b := (app_end M u _).symm.trans
        ((congrArg (endpoint M) e.symm).trans ((app_end M w _).trans ((mer_pole M _).mpr ((hr _).mpr hx))))
      have hy := (hr y).mp ((mer_pole M _).mp h)
      rw [expand_fixed t x (.inr hx),expand_fixed t y (.inr hy)]
      exact e
    · have h := unique_append M (p := d x) (q := d y) (w := w) (v := u)
        (fun h => hx ((hr _).mp h)) e
      rw [h.1,hi x y hx h.2])
  have he (w x t) : L (appendPart M (w,d x),t) = appendPart M (w,d (expand t x)) :=
    hL (w,x) t
  refine ⟨L,he,?_,?_⟩
  · intro z
    obtain ⟨⟨w,x⟩,rfl⟩ := hq.surjective z
    exact (he w x 0).trans (by rw [expand_fixed _ _ (.inl rfl)]; rfl)
  · intro w t
    obtain ⟨x,hx⟩ := hd (0,∞)
    have hrx : rim x := (hr x).mp (by rw [hx]; exact Or.inl rfl)
    have eq := he w x t
    rwa [expand_fixed _ _ (.inr hrx),hx,app_zero M _ _ (.inl rfl)] at eq

end Charts



set_option maxHeartbeats 800000 in
theorem james_equivalence (hc : cells) (hk : 1 ≤ k) :
    IsWeakHomotopyEquivalence (Union.compare M.run) := by
  obtain ⟨n,d,hd,hr,hi,hj⟩ := characteristic hc hk
  obtain ⟨U,ho,hb,H,hH,hH0,hHU,hH1⟩ := base_motion M d hd hr hi
  obtain ⟨L,hL,hL0,hLf⟩ := total_motion M d hd hr hi
  have inter (z : Total M) (t : I) : endpoint M (L (z,t)) = H (endpoint M z,t) := by
    obtain ⟨⟨w,p⟩,rfl⟩ := (append_quotient M).surjective z
    obtain ⟨x,rfl⟩ := hd p
    rw [hL,app_end,app_end]
    exact (hH x t).symm
  let V := endpoint M ⁻¹' U
  have hLV (z) (hz : z ∈ V) (t : I) : L (z,t) ∈ V := by
    change endpoint M _ ∈ U
    rw [inter]
    exact hHU _ hz t
  have hL1 (z : ↥V) : endpoint M (L (z.val,1)) = b :=
    (inter z.val 1).trans (hH1 _ z.property)
  obtain ⟨e,he⟩ := fiber_homeomorph M
  let r : C(↥V,JamesLimit M) :=
    ⟨fun z => e.symm ⟨L (z.val,1),hL1 z⟩, e.symm.continuous.comp
      ((L.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _)⟩
  have re (z : ↥V) : full M (r z) = L (z.val,1) := by
    have eq : e (r z) = ⟨L (z.val,1),hL1 z⟩ := e.apply_symm_apply _
    rw [he] at eq
    exact congrArg Subtype.val eq
  let j : C(JamesLimit M,↥V) :=
    ⟨fun w => ⟨full M w,show endpoint M (full M w) ∈ U from
      (show endpoint M (full M w) = b from w.val.target).symm ▸ hb⟩,
      (full_cont M).subtype_mk _⟩
  have inv : Function.LeftInverse r j :=
    fun w => full_inj M ((re (j w)).trans (hLf w 1))
  obtain ⟨H'⟩ := patch_motion U H hHU hH0 (ContinuousMap.const _ ⟨b,hb⟩)
    (fun y => hH1 _ y.property)
  obtain ⟨L'⟩ := patch_motion V L hLV hL0 (j.comp r) (fun z => (re z).symm)
  obtain ⟨chart,echart,_⟩ := product_chart M
  refine cover_comparison M U ho hb H' r j inv L' ?_ chart echart
  intro y
  by_cases hy : y.val = b
  · have surj (z : Total M) (hz : endpoint M z = y.val) : ∃ w, full M w = z := by
      obtain ⟨w,hw⟩ := e.surjective ⟨z,hz.trans hy⟩
      rw [he] at hw
      exact ⟨w,congrArg Subtype.val hw⟩
    apply patch_test M y _ ⟨full M,full_cont M⟩ (closed_full M).isEmbedding
      (fun w => w.val.target.trans hy.symm) surj
    intro g hg
    have eq : g = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro w
      exact (hg w ⟨j w,Subtype.ext (w.val.target.trans hy.symm)⟩ rfl).trans (inv w)
    rw [eq]
    exact P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)
  obtain ⟨x,hx⟩ := ((mer_quotient M).surjective.comp hd) y.val
  change meridian M (d x) = y.val at hx
  have hp : ¬edge (d x) := fun h => hy (hx.symm.trans ((mer_pole M _).mpr h))
  obtain ⟨emb,surj⟩ := range_vmap M hp
  have map_eq (w) : endpoint M (vmap M (d x) w) = y.val := (app_end M _ _).trans hx
  apply patch_test M y _ (vmap M (d x)) emb map_eq (fun z hz => surj z (hz.trans hx.symm))
  intro g hg
  have fin : edge (d (expand 1 x)) := by
    apply (mer_pole M _).mp
    exact (hH x 1).symm.trans (hH1 _ (show meridian M (d x) ∈ U by rw [hx]; exact y.property))
  apply translate M hj _ fin g
  intro w
  let z : ↥V := ⟨vmap M (d x) w,show endpoint M _ ∈ U by rw [map_eq]; exact y.property⟩
  have eq : g w = r z := hg w ⟨z,Subtype.ext (map_eq w)⟩ rfl
  exact (congrArg (full M) eq).trans ((re z).trans (hL w x 1))

end PartialWord

theorem unionEquivalences : JamesUnionSpec.unionEquivalences :=
  assemble fun _ _ hc _ hk _ M => PartialWord.james_equivalence M hc hk

end IndexGeometry.TOP05.JamesUnion

