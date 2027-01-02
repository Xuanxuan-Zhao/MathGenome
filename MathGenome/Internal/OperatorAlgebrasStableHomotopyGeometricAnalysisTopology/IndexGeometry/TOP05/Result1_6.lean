import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Sequential
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open Topology TopologicalSpace
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05
open SequentialResult SpaceBridge
open private piWindow forwardWindowComparison forwardWindow_obj nextWindowComparison nextWindow_obj nextIndex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

theorem stableGroupNatural : SequentialResult.groups.{u} := by
  intro k
  refine ⟨?_, fun i => (add_comm _ k).trans (tail_degree k i), fun _ => rfl, fun _ _ _ => rfl⟩
  unfold tailStart
  intro n
  omega

private def advance (E : Spectrum.{u}) (a b : ℕ) :
    colimit (piWindow (forwardShift E) a b) ≅ colimit (piWindow E (a+1) b) := by
  have (n : ℕ) : IsIso ((forwardWindowComparison E a b).app n) := by
    change IsIso (eqToHom (forwardWindow_obj E a b n))
    infer_instance
  have : IsIso (forwardWindowComparison E a b) := NatIso.isIso_of_isIso_app _
  exact asIso (colimMap (forwardWindowComparison E a b))

private def trim (E : Spectrum.{u}) (a b : ℕ) :
    colimit (piWindow E (a+1) (b+1)) ≅ colimit (piWindow E a b) := by
  have (n : ℕ) : IsIso ((nextWindowComparison E a b).app n) := by
    change IsIso (eqToHom (nextWindow_obj E a b n))
    infer_instance
  have : IsIso (nextWindowComparison E a b) := NatIso.isIso_of_isIso_app _
  exact (asIso (colimMap (nextWindowComparison E a b))).symm ≪≫
    asIso (colimit.pre (piWindow E a b) nextIndex)

theorem stableGroupForwardShift : SequentialResult.shift.{u} := by
  intro E k
  change Nonempty (colimit (piWindow (forwardShift E.obj) (tailStart k) (excessDegree k)) ≅
    colimit (piWindow E.obj (tailStart (k-1)) (excessDegree (k-1))))
  by_cases h : k ≤ 2
  · rw [show tailStart (k-1) = tailStart k + 1 by unfold tailStart; omega,
        show excessDegree (k-1) = excessDegree k by unfold excessDegree; omega]
    exact ⟨advance _ _ _⟩
  · rw [show tailStart (k-1) = tailStart k by unfold tailStart; omega,
        show excessDegree k = excessDegree (k-1) + 1 by unfold excessDegree; omega]
    exact ⟨advance _ _ _ ≪≫ trim _ _ _⟩

open private smashQ smashBase intoK fromK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_kprod_lift_left compactlyGenerated_prod_compact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private theorem quotientTest {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) (hs : Function.Surjective f)
    (hl : ∀ (D : Type u) [TopologicalSpace D] (g : B → D),
      Continuous (g ∘ f) → Continuous g) : IsQuotientMap f := by
  refine ⟨⟨le_antisymm ?_ hf.coinduced_le⟩, hs⟩
  exact continuous_id_iff_le.mp (@hl B (coinduced f inferInstance) id continuous_coinduced_rng)

private theorem collapseEq {A : Type u} {P : A → Prop} {a b : A} :
    Quot.mk (collapseRel P) a = Quot.mk (collapseRel P) b ↔ a = b ∨ P a ∧ P b := by
  constructor
  · intro h
    replace h := Quot.eq.mp h
    induction h with
    | rel _ _ h => exact .inr h
    | refl => exact .inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ i j =>
      rcases i with rfl|i
      · exact j
      rcases j with rfl|j
      · exact .inr i
      exact .inr ⟨i.1,j.2⟩
  · rintro (rfl|h)
    · rfl
    exact Quot.sound h

private abbrev Cube (n : ℕ) := Fin n → I
private def bd {n : ℕ} (v : Cube n) := ∃ i, v i = 0 ∨ v i = 1
private theorem bdSucc {n : ℕ} (v : Cube (n+1)) :
    bd v ↔ v 0 = 0 ∨ v 0 = 1 ∨ bd (Fin.tail v) := by
  unfold bd
  rw [Fin.exists_fin_succ, or_assoc]
  rfl

private def chart (X : Spaces.Objects.{u}) (n : ℕ) (p : Cube n × X.val) : level X n :=
  cell X n p.1 p.2

private theorem chartQ (X : Spaces.Objects.{u}) (n : ℕ) : IsQuotientMap (chart X n) := by
  induction n with
  | zero => exact isQuotientMap_snd
  | succ n ih =>
    let Y := level X n
    let f (p : Cube (n+1) × X.val) : I × Y := (p.1 0, chart X n (Fin.tail p.1,p.2))
    have cf : Continuous f :=
      ((continuous_apply 0).comp continuous_fst).prodMk (ih.continuous.comp
        ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd))
    let r (p : I × Cube n × X.val) : Cube (n+1) × X.val :=
      (Fin.cons p.1 p.2.1,p.2.2)
    have cr : Continuous r := by unfold r; fun_prop
    have fr (p) : f (r p) = (p.1, chart X n p.2) := by simp [f,r]
    have qf : IsQuotientMap f := by
      apply quotientTest cf
      · rintro ⟨t,y⟩
        obtain ⟨p,rfl⟩ := ih.surjective y
        exact ⟨r (t,p),fr _⟩
      intro D _ g hg
      apply ih.continuous_lift_prod_right
      exact (hg.comp cr).congr fun p => congrArg g (fr p)
    have qs : IsQuotientMap (fun p : I × Y => suspMk Y p.1 p.2) :=
      isQuotientMap_quot_mk
    exact qs.comp qf

private theorem chartBase (X : Spaces.Objects.{u}) (n : ℕ) (v : Cube n) (x : X.val) :
    cell X n v x = (level X n).point ↔ bd v ∨ x = X.val.point := by
  induction n with
  | zero => simp [bd, cell]; rfl
  | succ n ih =>
    change suspMk (level X n) (v 0) (cell X n (Fin.tail v) x) = suspMk _ 0 (level X n).point ↔ _
    unfold suspMk
    erw [collapseEq, bdSucc]
    simp only [Prod.mk.injEq, ih, or_assoc]
    tauto

private theorem chartEq (X : Spaces.Objects.{u}) (n : ℕ) (v w : Cube n) (x y : X.val)
    (h : cell X n v x = cell X n w y) :
    (v = w ∧ x = y) ∨ (bd v ∨ x = X.val.point) ∧ (bd w ∨ y = X.val.point) := by
  induction n with
  | zero => exact .inl ⟨Subsingleton.elim _ _,h⟩
  | succ n ih =>
    change suspMk (level X n) (v 0) (cell X n (Fin.tail v) x) =
      suspMk _ (w 0) (cell X n (Fin.tail w) y) at h
    unfold suspMk at h
    erw [collapseEq] at h
    rw [bdSucc, bdSucc w]
    simp only [Prod.mk.injEq, chartBase] at h
    rcases h with ⟨ht,h⟩|h
    · rcases ih _ _ h with ⟨hv,hx⟩|h'
      · left
        refine ⟨?_,hx⟩
        calc
          v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
          _ = w := by rw [ht,hv,Fin.cons_self_tail]
      tauto
    tauto

private theorem smashChartQ {n : ℕ} {S : BasedSpace.{u}} [CompactSpace S] [T2Space S]
    (q : C(Cube n,S)) (cover : ∀ z, z = S.point ∨ ∃ v, q v = z)
    (X : Spaces.Objects.{u}) :
    IsQuotientMap (fun p : Cube n × X.val => smashPoint S X.val (q p.1) p.2) := by
  let Y := X.val
  let := X.property.1
  let : UCompactlyGeneratedSpace.{u} (Y × S) := compactlyGenerated_prod_compact S
  let e := Homeomorph.prodComm Y S
  let : UCompactlyGeneratedSpace.{u} (S × Y) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  let m (p : S × Y) := smashPoint S Y p.1 p.2
  have qm : IsQuotientMap m := by
    have h := smashQ S Y
    change @IsQuotientMap (S × Y) _ (compactlyGenerated.{u} _) _ m at h
    rwa [← eq_compactlyGenerated] at h
  let f : Cube n × Y → S × Y := Prod.map q id
  have pf : IsProperMap f := q.continuous.isProperMap.prodMap isProperMap_id
  change IsQuotientMap (m ∘ f)
  have b (x : Y) : m (S.point,x) = (smash S Y).point := smashBase (.inl rfl)
  rw [isQuotientMap_iff_isClosed]
  constructor
  · intro z
    obtain ⟨⟨s,x⟩,rfl⟩ := qm.surjective z
    rcases cover s with rfl|⟨v,rfl⟩
    · exact ⟨((fun _ => 0),Y.point), (smashBase (.inr rfl)).trans (b x).symm⟩
    exact ⟨(v,x),rfl⟩
  intro s
  refine ⟨fun h => h.preimage (qm.continuous.comp pf.continuous), fun h => ?_⟩
  apply qm.isCoinducing.isClosed_preimage.mp
  have he : m ⁻¹' s = f '' ((m ∘ f) ⁻¹' s) ∪
      {p : S × Y | p.1 = S.point ∧ (smash S Y).point ∈ s} := by
    ext ⟨z,x⟩
    constructor
    · intro hz
      rcases cover z with rfl|⟨v,rfl⟩
      · exact Or.inr ⟨rfl, (b x) ▸ (show m (S.point,x) ∈ s from hz)⟩
      exact Or.inl ⟨(v,x),hz,rfl⟩
    rintro (⟨p,hp,hp'⟩|⟨hz,hz'⟩)
    · exact hp' ▸ (show f p ∈ m ⁻¹' s from hp)
    · change z = _ at hz
      subst z
      change m (S.point,x) ∈ s
      rwa [b]
  rw [he]
  exact (pf.isClosedMap _ h).union
    ((isClosed_eq continuous_fst continuous_const).inter isClosed_const)

private theorem compareQ {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B} {g : A → C} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ p r, f p = f r ↔ g p = g r) :
    ∃ e : B ≃ₜ C, ∀ p, e (f p) = g p := by
  let F := g ∘ Function.surjInv hf.surjective
  let G := f ∘ Function.surjInv hg.surjective
  have l (p) : F (f p) = g p := (h _ _).mp (Function.surjInv_eq hf.surjective _)
  have r (p) : G (g p) = f p := (h _ _).mpr (Function.surjInv_eq hg.surjective _)
  refine ⟨⟨⟨F,G,?_,?_⟩,?_,?_⟩,l⟩
  · intro x
    obtain ⟨p,rfl⟩ := hf.surjective x
    exact (congrArg G (l p)).trans (r p)
  · intro y
    obtain ⟨p,rfl⟩ := hg.surjective y
    exact (congrArg F (r p)).trans (l p)
  · exact hf.continuous_iff.mpr (hg.continuous.congr fun p => (l p).symm)
  · exact hg.continuous_iff.mpr (hf.continuous.congr fun p => (r p).symm)

private theorem sphereCharts (n : ℕ) :
    ∃ q : C(Cube n, sphereUp.{u} n),
      (∀ v, q v = (sphereUp n).point ↔ bd v) ∧
      (∀ v w, q v = q w → v = w ∨ q v = (sphereUp n).point) ∧
      (∀ z, z = (sphereUp n).point ∨ ∃ v, q v = z) := by
  cases n with
  | succ n =>
    obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison.{0} n
    let e : Spaces.sphere (n+1) ≃ₜ sphereUp.{u} (n+1) := Homeomorph.ulift.symm
    refine ⟨⟨e ∘ q,e.continuous.comp q.continuous⟩,fun v => e.injective.eq_iff.trans (hb v),
      fun v w h => (hf v w (e.injective h)).imp_right (congrArg e),fun z => ?_⟩
    exact .inr ((e.surjective.comp hq.surjective) z)
  | zero =>
    let a : P202.Cellular.Sphere 1 := ⟨EuclideanSpace.single 0 (-1), by
      simp [EuclideanSpace.single]⟩
    let e : P202.Cellular.Sphere 1 ≃ₜ sphereUp.{u} 0 := Homeomorph.ulift.symm
    have ha : e a ≠ (sphereUp 0).point := by
      intro h
      have hh := congrArg (fun z : P202.Cellular.Sphere 1 => z.val 0)
        (e.injective (show e a = e (Spaces.sphere 0).point from h))
      change (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 at hh
      norm_num [EuclideanSpace.single] at hh
    refine ⟨ContinuousMap.const _ (e a), ?_,fun _ _ _ => .inl (Subsingleton.elim _ _),?_⟩
    · intro v
      change e a = _ ↔ _
      simp [ha,bd]
    intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    have hx := mem_sphere_zero_iff_norm.mp x.property
    rw [EuclideanSpace.norm_eq] at hx
    rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at hx
    rcases (abs_eq zero_le_one).mp hx with hp|hm
    · left
      change e x = e (Spaces.sphere 0).point
      apply congrArg e
      apply Subtype.ext
      apply PiLp.ext
      intro i
      rw [Subsingleton.elim i 0]
      change x.val 0 = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      simpa [EuclideanSpace.single] using hp
    · right
      refine ⟨(fun _ => 0),congrArg e ?_⟩
      apply Subtype.ext
      apply PiLp.ext
      intro i
      rw [Subsingleton.elim i 0]
      simpa [a, EuclideanSpace.single] using hm.symm

theorem suspensionSpectrumLevels : SequentialResult.suspensionLevels.{u} := by
  intro n
  obtain ⟨q,hb,hf,hc⟩ := sphereCharts.{u} n
  refine ⟨q,hb,hf,hc,?_⟩
  intro X
  let S := sphereUp.{u} n
  let : CompactSpace S := inferInstanceAs (CompactSpace (ULift.{u} (P202.Cellular.Sphere (n+1))))
  let : T2Space S := inferInstanceAs (T2Space (ULift.{u} (P202.Cellular.Sphere (n+1))))
  have qm := smashChartQ (S := S) q hc X
  have base (v : Cube n) (x : X.val) (h : bd v ∨ x = X.val.point) :
      smashPoint S X.val (q v) x = (smash S X.val).point :=
    smashBase (h.imp_left (hb v).mpr)
  have same (p r : Cube n × X.val) : chart X n p = chart X n r ↔
      smashPoint S X.val (q p.1) p.2 = smashPoint S X.val (q r.1) r.2 := by
    obtain ⟨v,x⟩ := p
    obtain ⟨w,y⟩ := r
    constructor
    · intro h
      rcases chartEq X n v w x y h with ⟨rfl,rfl⟩|⟨a,b⟩
      · rfl
      exact (base v x a).trans (base w y b).symm
    · intro h
      change Quot.mk (collapseRel fun p : S × X.val => p.1 = S.point ∨ p.2 = X.val.point)
        (q v,x) = Quot.mk _ (q w,y) at h
      rw [collapseEq,Prod.mk.injEq] at h
      have join (a : bd v ∨ x = X.val.point) (b : bd w ∨ y = X.val.point) :=
        ((chartBase X n v x).mpr a).trans ((chartBase X n w y).mpr b).symm
      rcases h with ⟨h,rfl⟩|⟨a,b⟩
      · rcases hf v w h with rfl|k
        · rfl
        exact join (.inl ((hb v).mp k)) (.inl ((hb w).mp (h.symm.trans k)))
      exact join (a.imp_left (hb v).mp) (b.imp_left (hb w).mp)
  obtain ⟨e,he⟩ := compareQ (chartQ X n) qm same
  refine ⟨e,?_,fun v x => he (v,x)⟩
  let v : Cube n := fun _ => 0
  have h := (chartBase X n v X.val.point).mpr (.inr rfl)
  exact (congrArg e h.symm).trans ((he (v,X.val.point)).trans (base v _ (.inr rfl)))

end IndexGeometry.TOP05
