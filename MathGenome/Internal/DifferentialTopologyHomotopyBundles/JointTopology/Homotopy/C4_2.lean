import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberWeak

noncomputable section
universe u
namespace JointTopology.Homotopy.C4_2
open HCG HReplacements HCGMaps HPrism.Spec
open JointTopology.Homotopy.C4_2.Spec
open scoped unitInterval
set_option maxHeartbeats 800000

theorem replacement : replacementType.{u} :=
  ⟨HPathFib.endpoint, HPathFib.shrink, HFiberWeak.weak⟩

section Families
variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]
  {a b c d : X → B}

def Joint (w : ∀ x, Path (a x) (b x)) :=
  Continuous fun q : X × I => w q.1 q.2

def Deform (w v : ∀ x, Path (a x) (b x)) :=
  ∃ H : ∀ x, (w x).Homotopy (v x),
    Continuous fun q : (X × I) × I => H q.1.1 (q.1.2,q.2)

variable {w v r : ∀ x, Path (a x) (b x)}
  {g h : ∀ x, Path (b x) (c x)} {k : ∀ x, Path (c x) (d x)}

theorem Joint.append (hw : Joint w) (hg : Joint g) :
    Joint (fun x => (w x).trans (g x)) :=
  Path.trans_continuous_family w hw g hg

theorem Joint.rev (hw : Joint w) : Joint (fun x => (w x).symm) :=
  Path.symm_continuous_family w hw

theorem Deform.trans (hw : Deform w v) (hv : Deform v r) : Deform w r := by
  obtain ⟨H,hH⟩ := hw
  obtain ⟨G,hG⟩ := hv
  let f (q : X × I) : Path (w q.1 q.2) (v q.1 q.2) :=
    ⟨⟨fun t => H q.1 (t,q.2), (H q.1).continuous.comp
      (continuous_id.prodMk continuous_const)⟩, by simp, by simp⟩
  let l (q : X × I) : Path (v q.1 q.2) (r q.1 q.2) :=
    ⟨⟨fun t => G q.1 (t,q.2), (G q.1).continuous.comp
      (continuous_id.prodMk continuous_const)⟩, by simp, by simp⟩
  let swap := fun q : (X × I) × I => ((q.1.1,q.2),q.1.2)
  have cs : Continuous swap := by unfold swap; fun_prop
  refine ⟨fun x => (H x).trans (G x), ?_⟩
  exact (Path.trans_continuous_family f (hH.comp cs) l (hG.comp cs)).comp cs

theorem Joint.left (hw : Joint w) (hg : Deform g h) :
    Deform (fun x => (w x).trans (g x)) (fun x => (w x).trans (h x)) := by
  obtain ⟨H,hH⟩ := hg
  refine ⟨fun x => (Path.Homotopy.refl (w x)).hcomp (H x), ?_⟩
  exact Path.trans_continuous_family (fun q : X × I => w q.1)
    ((show Continuous _ from hw).comp (continuous_fst.fst.prodMk continuous_snd))
    (fun q => (H q.1).eval q.2) hH

open Path.Homotopy in
theorem Joint.unit (hw : Joint w) :
    Deform (fun x => (w x).trans (Path.refl (b x))) w := by
  let j : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
  let L := (reparam j (fun t => ⟨transReflReparamAux t, transReflReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext transReflReparamAux_zero)
    (Subtype.ext transReflReparamAux_one)).symm
  unfold Joint at hw
  exact ⟨fun x => transRefl (w x), hw.comp (continuous_fst.fst.prodMk
    (L.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩

open Path.Homotopy in
theorem Joint.assoc (hw : Joint w) (hg : Joint g) (hk : Joint k) :
    Deform (fun x => ((w x).trans (g x)).trans (k x))
      (fun x => (w x).trans ((g x).trans (k x))) := by
  let j : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
  let L := (reparam j (fun t => ⟨transAssocReparamAux t, transAssocReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext transAssocReparamAux_zero)
    (Subtype.ext transAssocReparamAux_one)).symm
  have hc := hw.append (hg.append hk)
  unfold Joint at hc
  exact ⟨fun x => transAssoc (w x) (g x) (k x), hc.comp (continuous_fst.fst.prodMk
    (L.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩

theorem Joint.cancel (hw : Joint w) (hg : Joint g) :
    Deform (fun x => ((w x).trans (g x)).trans (g x).symm) w := by
  have hb : Deform (fun x => (g x).trans (g x).symm) (fun x => Path.refl (b x)) := by
    let j : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
    let L := (Path.Homotopy.reflTransSymm j).symm
    unfold Joint at hg
    exact ⟨fun x => (Path.Homotopy.reflTransSymm (g x)).symm,
      hg.comp (continuous_fst.fst.prodMk
        (L.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩
  exact (hw.assoc hg hg.rev).trans ((hw.left hb).trans hw.unit)
end Families

variable {X E B : Type u} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B]
  (p : C(E,B))

theorem jointTrack {b : X → B} (x : ∀ i, hofib p (b i))
    (hx : Continuous fun i => (forgetK (x i)).val) :
    Joint (fun i => track p (x i)) := by
  have h := continuous_forgetK.comp (continuous_subtype_val.comp
    (continuous_forgetK.comp hx)).snd
  exact (h.comp continuous_fst).eval continuous_snd

theorem continuousPack [Generated X] {e : X → E} {b : X → B}
    {w : ∀ i, Path (p (e i)) (b i)} (he : Continuous e) (hw : Joint w) :
    Continuous fun i => (forgetK (pack p (e i) (w i))).val := by
  have hc : Continuous fun i => (w i).toContinuousMap :=
    ContinuousMap.continuous_of_continuous_uncurry _ hw
  exact continuous_toK (Continuous.subtype_mk (he.prodMk (continuous_toK hc)) _)

theorem continuousFiber [Generated X] {b : B} {x : X → hofib p b}
    (hx : Continuous fun i => (forgetK (x i)).val) : Continuous x :=
  (liftMap x).2 (continuous_induced_rng.mpr hx)

theorem continuousMove [Generated X] {b c : X → B} (x : ∀ i, hofib p (b i))
    (hx : Continuous fun i => (forgetK (x i)).val)
    {g : ∀ i, Path (b i) (c i)} (hg : Joint g) :
    Continuous fun i => (forgetK (move p (g i) (x i))).val :=
  continuousPack p ((continuous_pathSource p).comp hx) ((jointTrack p x hx).append hg)

theorem realize {Y : Type u} [TopologicalSpace Y] {a b : X → B}
    {w v : ∀ i, Path (a i) (b i)} (h : Deform w v)
    (R : ∀ i, Path (a i) (b i) → Y)
    (hc : ∀ W : ∀ q : X × I, Path (a q.1) (b q.1), Joint W →
      Continuous fun q => R q.1 (W q))
    (f g : C(X,Y)) (hf : ∀ i, R i (w i) = f i) (hg : ∀ i, R i (v i) = g i)
    (P : X → Y → Prop) (hp : ∀ i l, P i (R i l)) :
    ContinuousMap.HomotopicWith f g (fun F => ∀ i, P i (F i)) := by
  obtain ⟨H,hH⟩ := h
  refine ⟨{ toFun := fun q => R q.2 ((H q.2).eval q.1)
            continuous_toFun := (hc (fun q => (H q.1).eval q.2) hH).comp continuous_swap
            map_zero_left := fun i => (congrArg (R i) (H i).eval_zero).trans (hf i)
            map_one_left := fun i => (congrArg (R i) (H i).eval_one).trans (hg i)
            prop' := fun _ i => hp i _ }⟩

variable {b c d : B}

theorem fixedJoint (g : Path b c) : Joint (fun _ : X => g) :=
  g.continuous.comp continuous_snd

theorem fiberTrack (b : B) : Joint (fun i : hofib p b => track p i) :=
  jointTrack p (fun i : hofib p b => i) (continuous_subtype_val.comp continuous_forgetK)

def transportMap (g : Path b c) : C(hofib p b,hofib p c) :=
  ⟨move p g, continuousFiber p (continuousMove p (fun i : hofib p b => i)
    (continuous_subtype_val.comp continuous_forgetK) (fixedJoint g))⟩

theorem fiberRealize
    {w v : ∀ i : hofib p b, Path (p (pathSource p (forgetK i).val)) c}
    (h : Deform w v) (f g : C(hofib p b,hofib p c))
    (hf : ∀ i, pack p (pathSource p (forgetK i).val) (w i) = f i)
    (hg : ∀ i, pack p (pathSource p (forgetK i).val) (v i) = g i) :
    f.Homotopic g := by
  let := generatedProduct (hofib p b) I
  have hc : Continuous fun q : hofib p b × I => pathSource p (forgetK q.1).val :=
    (continuous_pathSource p).comp (continuous_subtype_val.comp
      (continuous_forgetK.comp continuous_fst))
  exact ⟨(realize h (fun i l => pack p (pathSource p (forgetK i).val) l)
    (fun _ hW => continuousFiber p (continuousPack p hc hW)) f g hf hg
    (fun _ _ => True) (fun _ _ => trivial)).some.toHomotopy⟩

theorem back (g : Path b c) :
    ((transportMap p g.symm).comp (transportMap p g)).Homotopic (ContinuousMap.id _) :=
  fiberRealize p ((fiberTrack p b).cancel (fixedJoint g)) _ _ (fun _ => rfl) (fun _ => rfl)

theorem transport : transportType.{u} := by
  intro E B _ _ p
  refine ⟨fun {_ _} => transportMap p, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro b c g h e
    obtain ⟨H⟩ := e
    have hh : Deform (fun _ : hofib p b => g) (fun _ => h) :=
      ⟨fun _ => H, H.continuous.comp (continuous_fst.snd.prodMk continuous_snd)⟩
    exact fiberRealize p ((fiberTrack p b).left hh) _ _ (fun _ => rfl) (fun _ => rfl)
  · intro b
    exact fiberRealize p (fiberTrack p b).unit _ _ (fun _ => rfl) (fun _ => rfl)
  · intro b c d g h
    exact fiberRealize p ((fiberTrack p b).assoc (fixedJoint g) (fixedJoint h))
      _ _ (fun _ => rfl) (fun _ => rfl)
  · intro b c g
    exact ⟨back p g, by simpa only [Path.symm_symm] using back p g.symm⟩

variable {n : ℕ} (a : C(Cube n,B)) (o : Cube n)

def segment (z : Cube n) (t : I) : Cube n :=
  fun i => ⟨(unitInterval.symm t : ℝ) * z i + (t : ℝ) * o i,
    show (unitInterval.symm t : ℝ) • (z i : ℝ) + (t : ℝ) • (o i : ℝ) ∈ I from
      convex_Icc _ _ (z i).2 (o i).2 (by unit_interval) (by unit_interval) (by simp)⟩

def radial (z : Cube n) : Path (a z) (a o) where
  toFun t := a (segment o z t)
  continuous_toFun := by unfold segment; fun_prop
  source' := by apply congrArg a; funext i; apply Subtype.ext; simp [segment]
  target' := by apply congrArg a; funext i; apply Subtype.ext; simp [segment]

theorem jointRadial {z : X → Cube n} (hz : Continuous z) :
    Joint (fun i => radial a o (z i)) := by
  change Continuous fun q : X × I => a (segment o (z q.1) q.2)
  unfold segment
  fun_prop

def put (z : Cube n) (x : hofib p (a z)) : Pull p a :=
  forgetK.symm ⟨((forgetK x).val,z),(forgetK x).property⟩

theorem continuousPut [Generated X] {z : X → Cube n} (hz : Continuous z)
    {x : ∀ i, hofib p (a (z i))} (hx : Continuous fun i => (forgetK (x i)).val) :
    Continuous fun i => put p a (z i) (x i) :=
  continuous_toK (Continuous.subtype_mk (hx.prodMk hz) _)

theorem baseCont : Continuous (base p a) :=
  (continuous_subtype_val.comp continuous_forgetK).snd

theorem pointCont : Continuous fun i => (forgetK (point p a i)).val :=
  (continuous_subtype_val.comp continuous_forgetK).fst

theorem centerCont : Continuous fun y : Triv p a o => (forgetK (forgetK y).1).val :=
  continuous_subtype_val.comp (continuous_forgetK.comp continuous_forgetK.fst)

def forward : C(Pull p a,Triv p a o) :=
  ⟨fun x => forgetK.symm (move p (radial a o (base p a x)) (point p a x),base p a x),
    continuous_toK ((continuousFiber p (continuousMove p (point p a) (pointCont p a)
      (jointRadial a o (baseCont p a)))).prodMk (baseCont p a))⟩

def backward : C(Triv p a o,Pull p a) :=
  ⟨fun y => put p a (forgetK y).2 (move p (radial a o (forgetK y).2).symm (forgetK y).1),
    continuousPut p a continuous_forgetK.snd (continuousMove p
      (fun y : Triv p a o => (forgetK y).1) (centerCont p a o)
      (jointRadial a o continuous_forgetK.snd).rev)⟩

theorem pullHomotopy :
    ContinuousMap.HomotopicWith ((backward p a o).comp (forward p a o)) (ContinuousMap.id _)
      (fun f => ∀ x, base p a (f x) = base p a x) := by
  let := generatedProduct (Pull p a) I
  have h := (jointTrack p (point p a) (pointCont p a)).cancel (jointRadial a o (baseCont p a))
  refine realize h (fun i l => put p a (base p a i)
    (pack p (pathSource p (forgetK (point p a i)).val) l)) ?_ _ _
    (fun _ => rfl) (fun _ => rfl) (fun i j => base p a j = base p a i) (fun _ _ => rfl)
  intro W hW
  exact continuousPut p a ((baseCont p a).comp continuous_fst)
    (continuousPack p ((continuous_pathSource p).comp ((pointCont p a).comp continuous_fst)) hW)

theorem productHomotopy :
    ContinuousMap.HomotopicWith ((forward p a o).comp (backward p a o)) (ContinuousMap.id _)
      (fun f => ∀ y, (forgetK (f y)).2 = (forgetK y).2) := by
  let := generatedProduct (Triv p a o) I
  have hz : Continuous fun y : Triv p a o => (forgetK y).2 := continuous_forgetK.snd
  have h := (jointTrack p (fun y : Triv p a o => (forgetK y).1) (centerCont p a o)).cancel
    (jointRadial a o hz).rev
  simp only [Path.symm_symm] at h
  refine realize h (fun y l => forgetK.symm
    (pack p (pathSource p (forgetK (forgetK y).1).val) l,(forgetK y).2)) ?_ _ _
    (fun _ => rfl) (fun _ => rfl)
    (fun y z : Triv p a o => (forgetK z).2 = (forgetK y).2) (fun _ _ => rfl)
  intro W hW
  exact continuous_toK ((continuousFiber p (continuousPack p
    ((continuous_pathSource p).comp ((centerCont p a o).comp continuous_fst)) hW)).prodMk
    (hz.comp continuous_fst))

theorem disk : diskType.{u} := by
  intro E B _ _ p n a o
  exact ⟨radial a o, forward p a o, backward p a o, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl, pullHomotopy p a o, productHomotopy p a o⟩

end JointTopology.Homotopy.C4_2
