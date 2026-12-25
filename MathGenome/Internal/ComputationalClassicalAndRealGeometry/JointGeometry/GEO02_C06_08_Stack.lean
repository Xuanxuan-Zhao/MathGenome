import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Stack
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.CAD

open Set
open _root_.Specs.JointGeometry.GEO13_Cylinders
open private stackCell_base exists_stackCell stackCell_unique cut_ne_height_of_band
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders

variable {n : ℕ} {base : _root_.Specs.JointGeometry.GEO13_Cylinders.Cell ℝ n}

private theorem continuous_cut (s : Stack base) (i : Fin s.count) :
    Continuous (s.cut i) := by
  have h := s.continuous_cut i
  have hreal : Preorder.topology ℝ = inferInstanceAs (TopologicalSpace ℝ) :=
    (OrderTopology.topology_eq_generate_intervals (α := ℝ)).symm
  have hcoord : _root_.Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n =
      inferInstanceAs (TopologicalSpace (Fin n → ℝ)) := by
    change @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => Preorder.topology ℝ) =
      @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => inferInstance)
    rw [hreal]
  rwa [hcoord, hreal] at h

private theorem continuous_init : Continuous (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  continuous_pi fun i => continuous_apply i.castSucc

private theorem continuous_snoc {A : Type*} [TopologicalSpace A]
    {x : A → Fin n → ℝ} {t : A → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun p => Fin.snoc (α := fun _ => ℝ) (x p) (t p)) := by
  apply continuous_pi
  refine Fin.lastCases ?_ (fun i => ?_)
  · simpa only [Fin.snoc_last] using ht
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using (continuous_apply i).comp hx

theorem sectionParametrization : Specs.CADStack.sectionParametrizationStatement := by
  intro n base s i
  let f : base.carrier → (sectionCell s i).carrier := fun x =>
    ⟨Fin.snoc x.val (s.cut i x), by
      change ∃ h : Fin.init (Fin.snoc (α := fun _ => ℝ) x.val _) ∈ base.carrier, _
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact ⟨x.property, trivial⟩⟩
  let g : (sectionCell s i).carrier → base.carrier := fun z =>
    ⟨Fin.init z.val, z.property.1⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro x
    exact Subtype.ext (Fin.init_snoc (α := fun _ => ℝ) (s.cut i x) x.val)
  · intro z
    apply Subtype.ext
    change Fin.snoc (Fin.init z.val) (s.cut i (g z)) = z.val
    rw [← z.property.2, Fin.snoc_init_self]
  · exact (continuous_snoc continuous_subtype_val (continuous_cut s i)).subtype_mk _
  · exact (continuous_init.comp continuous_subtype_val).subtype_mk _

/-- The fiber of a sector at a base point, expressed in the last coordinate. -/
private def BandHeight (s : Stack base) (j : Fin (s.count + 1))
    (x : base.carrier) (t : ℝ) : Prop :=
  (∀ i : Fin s.count, i.val < j.val → s.cut i x < t) ∧
  (∀ i : Fin s.count, j.val ≤ i.val → t < s.cut i x)

private theorem band_lower_iff (s : Stack base) (j : Fin (s.count + 1))
    (x : base.carrier) (t : ℝ) (hl : 0 < j.val) :
    (∀ i : Fin s.count, i.val < j.val → s.cut i x < t) ↔
      s.cut ⟨j.val - 1, by have := j.isLt; omega⟩ x < t := by
  have hj := j.isLt
  let k : Fin s.count := ⟨j.val - 1, by omega⟩
  refine ⟨fun h => h k (by change j.val - 1 < j.val; omega), ?_⟩
  intro h i hi
  exact ((s.strictMono_cut x).monotone (show i ≤ k by
    change i.val ≤ j.val - 1
    omega)).trans_lt h

private theorem band_upper_iff (s : Stack base) (j : Fin (s.count + 1))
    (x : base.carrier) (t : ℝ) (hu : j.val < s.count) :
    (∀ i : Fin s.count, j.val ≤ i.val → t < s.cut i x) ↔ t < s.cut ⟨j.val, hu⟩ x :=
  ⟨fun h => h ⟨j.val, hu⟩ le_rfl, fun h _ hi =>
    h.trans_le ((s.strictMono_cut x).monotone hi)⟩

private def bandBase {s : Stack base} {j : Fin (s.count + 1)}
    (z : (bandCell s j).carrier) : base.carrier :=
  ⟨Fin.init z.val, z.property.1⟩

private theorem continuous_bandBase {s : Stack base} {j : Fin (s.count + 1)} :
    Continuous (bandBase (s := s) (j := j)) :=
  (continuous_init.comp continuous_subtype_val).subtype_mk _

/-- A continuous change of coordinate in each fiber gives a homeomorphism of the band. -/
private theorem bandHomeomorph {A : Type*} [TopologicalSpace A]
    (s : Stack base) (j : Fin (s.count + 1))
    (height : base.carrier × A → ℝ)
    (param : ∀ x t, BandHeight s j x t → A)
    (hh : Continuous height)
    (hm : ∀ p, BandHeight s j p.1 (height p))
    (hleft : ∀ p, param p.1 (height p) (hm p) = p.2)
    (hright : ∀ x t h, height (x, param x t h) = t)
    (hp : Continuous (fun z : (bandCell s j).carrier =>
      param (bandBase z) (z.val (Fin.last n)) z.property.2)) :
    ∃ e : base.carrier × A ≃ₜ (bandCell s j).carrier,
      ∀ p, (e p).val = Fin.snoc p.1.val (height p) := by
  let f : base.carrier × A → (bandCell s j).carrier := fun p =>
    ⟨Fin.snoc p.1.val (height p), by
      change ∃ h : Fin.init (Fin.snoc (α := fun _ => ℝ) p.1.val _) ∈ base.carrier, _
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact ⟨p.1.property, hm p⟩⟩
  let g : (bandCell s j).carrier → base.carrier × A := fun z =>
    (bandBase z, param _ _ z.property.2)
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro p
    have hbase : (g (f p)).1 = p.1 := Subtype.ext
      (Fin.init_snoc (α := fun _ => ℝ) (height p) p.1.val)
    apply Prod.ext hbase
    change param (g (f p)).1 ((f p).val (Fin.last n)) _ = p.2
    have ht : (f p).val (Fin.last n) = height p :=
      Fin.snoc_last (α := fun _ => ℝ) (height p) p.1.val
    have param_congr {x x' : base.carrier} {t t' : ℝ} (hx : x = x') (ht' : t = t')
        (h : BandHeight s j x t) (h' : BandHeight s j x' t') :
        param x t h = param x' t' h' := by
      subst x'
      subst t'
      rfl
    exact (param_congr hbase ht _ (hm p)).trans (hleft p)
  · intro z
    apply Subtype.ext
    change Fin.snoc (Fin.init z.val) (height (g z)) = z.val
    rw [show height (g z) = z.val (Fin.last n) from hright _ _ _, Fin.snoc_init_self]
  · exact (continuous_snoc (continuous_subtype_val.comp continuous_fst) hh).subtype_mk _
  · exact continuous_bandBase.prodMk hp

theorem boundedBandParametrization :
    Specs.CADStack.boundedBandParametrizationStatement := by
  intro n base s j hl hu
  let lo : Fin s.count := ⟨j.val - 1, by omega⟩
  let hi : Fin s.count := ⟨j.val, hu⟩
  let a := s.cut lo
  let b := s.cut hi
  have hab (x : base.carrier) : a x < b x := s.strictMono_cut x (show lo < hi by
    change j.val - 1 < j.val
    omega)
  have fiber (x : base.carrier) (t : ℝ) : BandHeight s j x t ↔ a x < t ∧ t < b x :=
    and_congr (band_lower_iff s j x t hl) (band_upper_iff s j x t hu)
  let height (p : base.carrier × (Ioo (0 : ℝ) 1 : Set ℝ)) :=
    a p.1 + p.2.val * (b p.1 - a p.1)
  let param (x : base.carrier) (t : ℝ) (h : BandHeight s j x t) :
      (Ioo (0 : ℝ) 1 : Set ℝ) :=
    ⟨(t - a x) / (b x - a x), by
      obtain ⟨hlo, hhi⟩ := (fiber x t).mp h
      have hd := sub_pos.mpr (hab x)
      exact ⟨div_pos (sub_pos.mpr hlo) hd, (div_lt_iff₀ hd).mpr (by linarith)⟩⟩
  refine bandHomeomorph s j height param ?_ ?_ ?_ ?_ ?_
  · have ha := (continuous_cut s lo).comp (continuous_fst (X := base.carrier)
      (Y := (Ioo (0 : ℝ) 1 : Set ℝ)))
    have hb := (continuous_cut s hi).comp (continuous_fst (X := base.carrier)
      (Y := (Ioo (0 : ℝ) 1 : Set ℝ)))
    exact ha.add ((continuous_subtype_val.comp continuous_snd).mul (hb.sub ha))
  · intro p
    apply (fiber _ _).mpr
    obtain ⟨hp0, hp1⟩ := p.2.property
    have hd := sub_pos.mpr (hab p.1)
    have hpos := mul_pos hp0 hd
    have hlt := mul_lt_mul_of_pos_right hp1 hd
    dsimp [height]
    constructor <;> linarith
  · intro p
    apply Subtype.ext
    change (a p.1 + p.2.val * (b p.1 - a p.1) - a p.1) / (b p.1 - a p.1) = p.2.val
    apply (div_eq_iff (sub_ne_zero.mpr (hab p.1).ne')).mpr
    ring
  · intro x t h
    change a x + (t - a x) / (b x - a x) * (b x - a x) = t
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hab x).ne')]
    ring
  · have ht : Continuous (fun z : (bandCell s j).carrier => z.val (Fin.last n)) :=
      (continuous_apply (Fin.last n)).comp continuous_subtype_val
    have ha := (continuous_cut s lo).comp (continuous_bandBase (s := s) (j := j))
    have hb := (continuous_cut s hi).comp (continuous_bandBase (s := s) (j := j))
    exact ((ht.sub ha).div (hb.sub ha) (fun z => sub_ne_zero.mpr (hab (bandBase z)).ne')).subtype_mk _

theorem lowerBandParametrization :
    Specs.CADStack.lowerBandParametrizationStatement := by
  intro n base s j hj hc
  let hi : Fin s.count := ⟨0, hc⟩
  let b := s.cut hi
  have fiber (x : base.carrier) (t : ℝ) : BandHeight s j x t ↔ t < b x := by
    have hu : j.val < s.count := by omega
    have hi' : (⟨j.val, hu⟩ : Fin s.count) = hi := Fin.ext hj
    refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
    · simpa only [hi'] using (band_upper_iff s j x t hu).mp h.2
    · intro i hlt
      omega
    · exact (band_upper_iff s j x t hu).mpr (by simpa only [hi'] using h)
  let height (p : base.carrier × (Ioi (0 : ℝ) : Set ℝ)) := b p.1 - p.2.val
  let param (x : base.carrier) (t : ℝ) (h : BandHeight s j x t) : (Ioi (0 : ℝ) : Set ℝ) :=
    ⟨b x - t, sub_pos.mpr ((fiber x t).mp h)⟩
  refine bandHomeomorph s j height param ?_ ?_ ?_ ?_ ?_
  · exact ((continuous_cut s hi).comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)
  · intro p
    exact (fiber _ _).mpr (sub_lt_self _ p.2.property)
  · intro p
    apply Subtype.ext
    change b p.1 - (b p.1 - p.2.val) = p.2.val
    ring
  · intro x t h
    change b x - (b x - t) = t
    ring
  · exact (((continuous_cut s hi).comp (continuous_bandBase (s := s) (j := j))).sub
      ((continuous_apply (Fin.last n)).comp continuous_subtype_val)).subtype_mk _

theorem upperBandParametrization :
    Specs.CADStack.upperBandParametrizationStatement := by
  intro n base s j hj hc
  let lo : Fin s.count := ⟨s.count - 1, by omega⟩
  let a := s.cut lo
  have fiber (x : base.carrier) (t : ℝ) : BandHeight s j x t ↔ a x < t := by
    have hl : 0 < j.val := by omega
    have lo' : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin s.count) = lo :=
      Fin.ext (by dsimp [lo]; omega)
    refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
    · simpa only [lo'] using (band_lower_iff s j x t hl).mp h.1
    · exact (band_lower_iff s j x t hl).mpr (by simpa only [lo'] using h)
    · intro i hle
      have := i.isLt
      omega
  let height (p : base.carrier × (Ioi (0 : ℝ) : Set ℝ)) := a p.1 + p.2.val
  let param (x : base.carrier) (t : ℝ) (h : BandHeight s j x t) : (Ioi (0 : ℝ) : Set ℝ) :=
    ⟨t - a x, sub_pos.mpr ((fiber x t).mp h)⟩
  refine bandHomeomorph s j height param ?_ ?_ ?_ ?_ ?_
  · exact ((continuous_cut s lo).comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  · intro p
    exact (fiber _ _).mpr (lt_add_of_pos_right _ p.2.property)
  · intro p
    apply Subtype.ext
    change a p.1 + p.2.val - a p.1 = p.2.val
    ring
  · intro x t h
    change a x + (t - a x) = t
    ring
  · exact (((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
      ((continuous_cut s lo).comp (continuous_bandBase (s := s) (j := j)))).subtype_mk _

theorem emptyStackParametrization :
    Specs.CADStack.emptyStackParametrizationStatement := by
  intro n base s hc j
  refine bandHomeomorph s j Prod.snd (fun _ t _ => t) continuous_snd ?_
    (fun _ => rfl) (fun _ _ _ => rfl) ((continuous_apply _).comp continuous_subtype_val)
  intro p
  have noIndex (i : Fin s.count) : False := by have := i.isLt; omega
  exact ⟨fun i _ => (noIndex i).elim, fun i _ => (noIndex i).elim⟩

private theorem connected_of_parametrization {A : Type*} [TopologicalSpace A]
    [ConnectedSpace A] {B : Type*} [TopologicalSpace B] {d : Set B} (e : A ≃ₜ d) :
    IsConnected d :=
  isConnected_iff_connectedSpace.mpr (e.surjective.connectedSpace e.continuous)

theorem stackPartition : Specs.CADStack.stackPartitionStatement := by
  intro n base s hbase
  refine ⟨fun z => ⟨?_, ?_⟩, fun i => ⟨GEO13.stackCellProject s i, ?_⟩⟩
  · intro hz
    obtain ⟨i, hi⟩ := exists_stackCell s hz
    exact ⟨i, hi, fun _ hj => stackCell_unique s hj hi⟩
  · rintro ⟨i, hi, _⟩
    exact stackCell_base s i hi
  · let := Subtype.connectedSpace hbase
    cases i with
    | inl i =>
      obtain ⟨e, _⟩ := sectionParametrization s i
      exact connected_of_parametrization e
    | inr j =>
      by_cases hc : s.count = 0
      · let : ConnectedSpace ℝ :=
          connectedSpace_iff_univ.mpr ⟨univ_nonempty, ordConnected_univ.isPreconnected⟩
        obtain ⟨e, _⟩ := emptyStackParametrization s hc j
        exact connected_of_parametrization e
      · let := Subtype.connectedSpace (isConnected_Ioi (a := (0 : ℝ)))
        by_cases hl : j.val = 0
        · obtain ⟨e, _⟩ := lowerBandParametrization s j hl (by omega)
          exact connected_of_parametrization e
        · by_cases hu : j.val = s.count
          · obtain ⟨e, _⟩ := upperBandParametrization s j hu (by omega)
            exact connected_of_parametrization e
          · let := Subtype.connectedSpace (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))
            have hj := j.isLt
            obtain ⟨e, _⟩ := boundedBandParametrization s j (by omega) (by omega)
            exact connected_of_parametrization e

private theorem sign_constant_of_nonvanishing {A : Type*} [TopologicalSpace A] {d : Set A}
    (hd : IsPreconnected d) {f : A → ℝ} (hf : ContinuousOn f d)
    (hn : ∀ z ∈ d, f z ≠ 0) {z w : A} (hz : z ∈ d) (hw : w ∈ d) :
    SignType.sign (f z) = SignType.sign (f w) := by
  have no_change {x y : A} (hx : x ∈ d) (hy : y ∈ d) (hxsign : f x < 0)
      (hysign : 0 < f y) : False := by
    obtain ⟨v, hv, hv0⟩ := hd.intermediate_value hx hy hf
      (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hxsign.le, hysign.le⟩)
    exact hn v hv hv0
  rcases lt_or_gt_of_ne (hn z hz) with hzl | hzu <;>
    rcases lt_or_gt_of_ne (hn w hw) with hwl | hwu
  · rw [sign_neg hzl, sign_neg hwl]
  · exact (no_change hz hw hzl hwu).elim
  · exact (no_change hw hz hwl hzu).elim
  · rw [sign_pos hzu, sign_pos hwu]

theorem stackSign : Specs.CADStack.stackSignStatement := by
  intro n base s f hbase hf hzeros i
  have hcell := ((stackPartition s hbase).2 i).2
  have hsub : (stackCell s i).carrier ⊆ Fin.init ⁻¹' base.carrier :=
    fun _ hz => stackCell_base s i hz
  intro z hz w hw
  rcases hzeros with hall | ⟨hsection, hincidence⟩
  · rw [hall z (hsub hz), hall w (hsub hw)]
  · apply Or.elim (show (∀ v ∈ (stackCell s i).carrier, f v = 0) ∨
        (∀ v ∈ (stackCell s i).carrier, f v ≠ 0) from ?_)
    · intro hzall
      rw [hzall z hz, hzall w hw]
    · intro hn
      exact sign_constant_of_nonvanishing hcell.isPreconnected (hf.mono hsub) hn hz hw
    · cases i with
      | inl k =>
        have onSection (v : Fin (n + 1) → ℝ) (hv : v ∈ (sectionCell s k).carrier) :
            Fin.snoc (Fin.init v) (s.cut k ⟨Fin.init v, hv.1⟩) = v := by
          rw [← hv.2, Fin.snoc_init_self]
        rcases hincidence k with hall | hnone
        · exact Or.inl (fun v hv => onSection v hv ▸ hall ⟨Fin.init v, hv.1⟩)
        · exact Or.inr (fun v hv => onSection v hv ▸ hnone ⟨Fin.init v, hv.1⟩)
      | inr j =>
        refine Or.inr (fun v hv hv0 => ?_)
        obtain ⟨k, hk⟩ := hsection v hv.1 hv0
        exact cut_ne_height_of_band s hv k hk

end JointGeometry.CAD
