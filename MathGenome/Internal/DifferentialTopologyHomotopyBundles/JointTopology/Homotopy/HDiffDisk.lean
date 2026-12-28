import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDiffDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology P202.Topology P202.Topology.DiskCollar
namespace JointTopology.Homotopy.HDiffDisk
open Spec

theorem frames : Spec.frames := by
  intro m
  obtain ⟨d,h⟩ := DiskCube.exists_pair_homeomorph m
  exact ⟨⟨d,h⟩⟩

variable {m n : ℕ} {X : Type u} [TopologicalSpace X]

lemma absolute (e : Frame (n+1)) (g : C(ClosedDisk (n+1),X)) :
    C1_3.Spec.Absolute ((inward (e.d 0)).map g.continuous) (change e g) :=
  fun _ _ H => CubeCollar.class_eq_of_moving H

theorem naturality : Spec.naturality.{u,v} := by
  intro n e X Y _ _ k f g h
  apply (change e (k.comp g)).injective
  have H := (C1_3.naturality X Y k (n+1)).1 _ _ _ _ _ (absolute e g)
    (absolute e (k.comp g)) (diff e f g h)
  rw [← H]
  unfold diff
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, higherInducedFormula]
  apply congrArg cubeClass
  ext z
  change k (if _ then _ else _) = if _ then _ else _
  split <;> rfl

private lemma pull_eq (e : Frame m) {a b : C(ClosedDisk m,X)} {x : X}
    {ha : ∀ z ∈ DiskBoundary m, a z = x} {hb : ∀ z ∈ DiskBoundary m, b z = x}
    (H : a.HomotopyRel b (DiskBoundary m)) :
    cubeClass (pull e a ha) = cubeClass (pull e b hb) := by
  apply (higherClassEquality m X x _ _).mpr
  exact ⟨{
    toFun := fun p => H (p.1,e.d p.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (e.d.continuous.comp continuous_snd))
    map_zero_left := fun z => H.apply_zero _
    map_one_left := fun z => H.apply_one _
    prop' := fun t z hz => H.eq_fst t ((e.bd z).mp hz) }⟩

private lemma unpull (e : Frame m) {a b : C(ClosedDisk m,X)} {x : X}
    {ha : ∀ z ∈ DiskBoundary m, a z = x} {hb : ∀ z ∈ DiskBoundary m, b z = x}
    (h : cubeClass (pull e a ha) = cubeClass (pull e b hb)) :
    a.HomotopicRel b (DiskBoundary m) := by
  obtain ⟨H⟩ := (higherClassEquality m X x _ _).mp h
  exact ⟨{
    toFun := fun p => H (p.1,e.d.symm p.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (e.d.symm.continuous.comp continuous_snd))
    map_zero_left := fun z => (H.apply_zero _).trans (congrArg a (e.d.apply_symm_apply z))
    map_one_left := fun z => (H.apply_one _).trans (congrArg b (e.d.apply_symm_apply z))
    prop' := fun t z hz => (H.eq_fst t ((e.bd (e.d.symm z)).mpr (by simpa using hz))).trans
      (congrArg a (e.d.apply_symm_apply z)) }⟩

private lemma sameClass (e : Frame m) (f k g : C(ClosedDisk m,X))
    (h : Same f g) (j : Same k g) :
    cubeClass (glued e f g h) = cubeClass (glued e k g j) ↔
      f.HomotopicRel k (DiskBoundary m) := by
  constructor
  · intro eq
    unfold glued at eq
    obtain ⟨H⟩ := unpull e eq
    exact ⟨((cancellation f g h).trans (restoreHomotopy g _ _
      (fun _ hz => normalize_boundary f g h hz)
      (fun _ hz => normalize_boundary k g j hz) H)).trans (cancellation k g j).symm⟩
  rintro ⟨H⟩
  apply pull_eq
  refine {
    toFun := fun p => if ‖p.2.val‖ ≤ 1/2 then H (p.1,dilate 2 p.2)
      else g (ray (2 - 2 * ‖p.2.val‖) p.2)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · apply continuous_if_le continuous_snd.subtype_val.norm continuous_const
    · exact (H.continuous.comp (continuous_fst.prodMk
        (continuous_dilate.comp (continuous_const.prodMk continuous_snd)))).continuousOn
    · exact (g.continuous.comp (continuous_ray.comp
        ((continuous_const.sub (continuous_snd.subtype_val.norm.const_mul 2)).prodMk continuous_snd))).continuousOn
    · intro p hp
      have hd : dilate 2 p.2 ∈ DiskBoundary m := dilate_boundary (by norm_num) (by linarith)
      rw [H.eq_fst _ hd,h _ hd,ray_eq_dilate _ _ (by linarith),hp]
      norm_num
  · intro z
    simp only [DiskCollar.normalize, ContinuousMap.coe_mk,H.apply_zero]
  · intro z
    simp only [DiskCollar.normalize, ContinuousMap.coe_mk,H.apply_one]
  · intro t z hz
    change ‖z.val‖ = 1 at hz
    norm_num [DiskCollar.normalize,hz]

private lemma cd {T : Type*} [TopologicalSpace T] {c : T → ℝ} {z : T → ClosedDisk m}
    (hc : Continuous c) (hz : Continuous z) : Continuous (fun t => dilate (c t) (z t)) := by
  unfold dilate
  exact continuous_project.comp (hc.smul hz.subtype_val)

private lemma diagonal (e : Frame (n+1)) (g : C(ClosedDisk (n+1),X)) :
    cubeClass (glued e g g (fun _ _ => rfl)) = 1 := by
  let i := ContinuousMap.id (ClosedDisk (n+1))
  let w := glued e i i (fun _ _ => rfl)
  rw [← (higherGroupConvention n X (g (center _))).2.1]
  apply (higherClassEquality _ _ _ _ _).mpr
  refine ⟨{
    toFun := fun p => g (dilate (1 - (p.1 : ℝ)) (w.val p.2))
    continuous_toFun := by
      apply g.continuous.comp
      apply cd
      · fun_prop
      · exact w.val.continuous.comp continuous_snd
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    simp only [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, dilate_one]
    change g (if _ then _ else _) = if _ then _ else _
    split <;> rfl
  · intro z
    change g _ = g (center _)
    simp [dilate]
  · intro t z hz
    have hw : w.val z = center _ := GenLoop.boundary w z hz
    have hb : (glued e g g (fun _ _ => rfl)).val z = g (center _) :=
      GenLoop.boundary _ z hz
    change g (dilate (1 - (t : ℝ)) (w.val z)) = _
    rw [hw,hb]
    simp [dilate,center]

theorem vanishing : Spec.vanishing.{u} := by
  intro n e X _ f g h
  rw [← sameClass e f g g h (fun _ _ => rfl), diagonal]
  unfold diff
  rw [map_eq_one_iff _ (change e g).symm.injective]

private lemma outside {z : ClosedDisk m} {c : ℝ} (hc : 0 ≤ c)
    (hz : 1 ≤ c * ‖z.val‖) : dilate c z ∈ DiskBoundary m := by
  change ‖(project (c • z.val)).val‖ = 1
  have h : 1 ≤ ‖c • z.val‖ := by
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  simp only [project,max_eq_right h,norm_smul (‖c • z.val‖)⁻¹,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (by linarith)

private def foldDisk (m : ℕ) : C(ClosedDisk m,ClosedDisk m) :=
  let i := ContinuousMap.id (ClosedDisk m)
  let r := restore i (ContinuousMap.const _ (center m)) (fun _ _ => rfl)
  DiskCollar.normalize r i (fun _ hz => restore_boundary _ _ _ hz)

private lemma fold_inner (z : ClosedDisk m) (hz : ‖z.val‖ ≤ 1/4) :
    foldDisk m z = center _ := by
  have hd := dilate_norm (z := z) (c := 2) (by norm_num) (by linarith)
  simp only [foldDisk, DiskCollar.normalize, restore, ContinuousMap.coe_mk,
    ite_eq_left (show ‖z.val‖ ≤ 1/2 by linarith), hd,
    ite_eq_left (show 2 * ‖z.val‖ ≤ 1/2 by linarith)]
  rfl

private lemma doubleFormula (g a : C(ClosedDisk m,X))
    (ha : ∀ z ∈ DiskBoundary m, a z = g (center _)) (z : ClosedDisk m) :
    DiskCollar.normalize (restore g a ha) g (fun _ hz => restore_boundary _ _ _ hz) z =
      if ‖z.val‖ ≤ 1/4 then a (dilate 4 z) else g (foldDisk m z) := by
  simp only [foldDisk,DiskCollar.normalize,restore,ContinuousMap.coe_mk,ContinuousMap.id_apply]
  by_cases h : ‖z.val‖ ≤ 1/2
  · have hd : 2 * ‖z.val‖ ≤ 1 := by linarith
    rw [ite_eq_left h,ite_eq_left h,dilate_norm (by norm_num) hd,dilate_dilate (by norm_num) hd]
    split_ifs <;> first | rfl | linarith | norm_num
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by linarith : ¬ ‖z.val‖ ≤ 1/4)]

private lemma doubleCancel (g a : C(ClosedDisk m,X))
    (ha : ∀ z ∈ DiskBoundary m, a z = g (center _)) :
    a.HomotopicRel
      (DiskCollar.normalize (restore g a ha) g (fun _ hz => restore_boundary _ _ _ hz))
      (DiskBoundary m) := by
  let b : C(ClosedDisk m,X) := ⟨fun z => a (dilate 4 z),
    by apply a.continuous.comp; exact cd continuous_const continuous_id⟩
  have hb (z : ClosedDisk m) (hz : z ∈ DiskBoundary m) : b z = g (center _) := by
    change ‖z.val‖ = 1 at hz
    exact ha _ (outside (by norm_num : (0:ℝ) ≤ 4) (by linarith))
  have ab : a.HomotopicRel b (DiskBoundary m) := by
    refine ⟨{
      toFun := fun p => a (dilate (1 + 3 * (p.1 : ℝ)) p.2)
      continuous_toFun := by apply a.continuous.comp; apply cd <;> fun_prop
      map_zero_left := by intro z; simp
      map_one_left := by intro z; norm_num [b]
      prop' := ?_ }⟩
    intro t z hz
    rw [ha z hz]
    change ‖z.val‖ = 1 at hz
    exact ha _ (outside (by linarith [t.property.1]) (by rw [hz]; linarith [t.property.1]))
  apply ab.trans
  refine ⟨{
    toFun := fun p => if ‖p.2.val‖ ≤ 1/4 then b p.2
      else g (dilate p.1 (foldDisk m p.2))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply continuous_if_le continuous_snd.subtype_val.norm continuous_const
    · exact (b.continuous.comp continuous_snd).continuousOn
    · apply Continuous.continuousOn
      apply g.continuous.comp
      exact cd continuous_fst.subtype_val ((foldDisk m).continuous.comp continuous_snd)
    · intro p hp
      rw [fold_inner _ hp.le]
      change a (dilate 4 _) = _
      rw [ha _ (dilate_boundary (by norm_num) (by linarith))]
      simp [dilate,center]
  · intro z
    split
    · rfl
    · rename_i h
      change _ = a (dilate 4 z)
      rw [ha _ (outside (by norm_num) (by linarith))]
      simp [dilate]
  · intro z
    rw [doubleFormula]
    simp [b]
  · intro t z hz
    have hw : foldDisk m z = center _ := normalize_boundary _ _ (fun _ hx => restore_boundary _ _ _ hx) hz
    change (if ‖z.val‖ ≤ 1/4 then b z else g (dilate t (foldDisk m z))) = b z
    rw [hw,hb z hz]
    change ‖z.val‖ = 1 at hz
    norm_num [hz,dilate,center]

lemma put_same (e : Frame m) (g : C(ClosedDisk m,X)) (a : CubeMap m (g (center _))) :
    Same (put e g a) g := fun _ hz => restore_boundary _ _ _ hz

lemma class_put (e : Frame m) (g : C(ClosedDisk m,X)) (a : CubeMap m (g (center _))) :
    cubeClass (glued e (put e g a) g (put_same e g a)) = cubeClass a := by
  let b := a.val.comp (⟨e.d.symm,e.d.symm.continuous⟩ : C(ClosedDisk m,UnitCube m))
  have hb : ∀ z ∈ DiskBoundary m, b z = g (center _) :=
    fun z hz => GenLoop.boundary a _ ((e.bd _).mpr (by simpa using hz))
  have eq : pull e b hb = a := by
    ext z
    exact congrArg a.val (e.d.symm_apply_apply z)
  obtain ⟨H⟩ := doubleCancel g b hb
  exact (pull_eq e (ha := hb) (hb := fun _ hz =>
    normalize_boundary (put e g a) g (put_same e g a) hz) H).symm.trans (congrArg cubeClass eq)

lemma track (e : Frame (n+1)) (g : C(ClosedDisk (n+1),X))
    (a : CubeMap (n+1) (g (center _))) (t : I) :
    put e g a (dilate (1 - (t : ℝ)/2) (e.d 0)) = g (inward (e.d 0) t) := by
  have hp : ‖(e.d 0).val‖ = 1 := (e.bd 0).mp ⟨0,Or.inl rfl⟩
  have h0 := t.property.1
  have h1 := t.property.2
  let c := 1 - (t : ℝ)/2
  have hc : 0 ≤ c := by unfold c; linarith
  have hd : c * ‖(e.d 0).val‖ ≤ 1 := by rw [hp]; unfold c; linarith
  have hn := dilate_norm hc hd
  rw [hp,mul_one] at hn
  let z := dilate c (e.d 0)
  change ‖z.val‖ = c at hn
  change (if ‖z.val‖ ≤ 1/2 then a.val (e.d.symm (dilate 2 z))
    else g (ray (2 * ‖z.val‖ - 1) z)) = g (dilate (1 - (t : ℝ)) (e.d 0))
  unfold c at hn
  split
  · have ht : (t : ℝ) = 1 := by linarith
    have hz : dilate 2 z ∈ DiskBoundary (n+1) := dilate_boundary (by norm_num) (by linarith)
    have hb := GenLoop.boundary a (e.d.symm (dilate 2 z)) ((e.bd _).mpr (by simpa using hz))
    rw [ht,sub_self]
    simpa [dilate] using hb
  · rw [ray_eq_dilate _ _ (by linarith),hn]
    unfold z
    rw [dilate_dilate hc hd]
    congr 2
    unfold c
    rw [div_mul_cancel₀ _ (by linarith : 1 - (t : ℝ)/2 ≠ 0)]
    ring

theorem insertion : Spec.insertion.{u} := by
  intro n e X _ f g h
  let b := glued e f g h
  have prod := (higherGroupConvention (n+1) X (g (center _))).1 (0 : Fin (n+2))
  refine ⟨absolute e g, ?_, fun a t => track e g _ t, ?_⟩
  · apply (sameClass e f _ g h (put_same e g (GenLoop.transAt 0 GenLoop.const b))).mp
    rw [class_put,prod,(higherGroupConvention (n+1) X (g (center _))).2.1,one_mul]
  · intro c
    refine ⟨cubeClass_surjective _, ?_⟩
    intro a ha
    refine ⟨put_same e g (GenLoop.transAt 0 a b), ?_⟩
    apply (change e g).injective
    unfold diff
    rw [MulEquiv.apply_symm_apply,class_put,prod,ha,map_mul,MulEquiv.apply_symm_apply]
    exact mul_comm _ _

end JointTopology.Homotopy.HDiffDisk
