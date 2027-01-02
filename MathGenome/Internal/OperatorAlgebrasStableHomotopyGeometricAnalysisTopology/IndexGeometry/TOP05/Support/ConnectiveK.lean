import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectiveK
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuRelativeTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuStableProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels JointGeometry.CWReplacement
open CategoryTheory CategoryTheory.Limits
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ConnectiveK
open OrthogonalSpec ConfigurationSpec ConnectiveSpec
open KuStableProduct (Positive stepEquiv Cube)

theorem stable_step (E : Spectrum.{0}) (h : Positive E) (j : ℤ) (i : ℕ)
    (hi : 0 < tailStart j + i) :
    IsIso ((stablePiDiagram E j).map (homOfLE (Nat.le_succ i))) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
  let k := tailStart j + i
  let d := excessDegree j + i
  let f := (piMap (E.structureMap k) (d+1)).comp (suspendPi (E.stage k) d)
  have he : (fun x => f x) = ⇑(stepEquiv E h k (d+2) hi) := by
    funext x
    refine Quotient.inductionOn x fun b => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  change Function.Bijective (fun x => f x)
  rw [he]
  exact Equiv.bijective _

theorem stable_ι (E : Spectrum.{0}) (h : Positive E) (j : ℤ) (r : ℕ)
    (hr : 0 < tailStart j + r) :
    IsIso (colimit.ι (stablePiDiagram E j) r) := by
  have H : (stablePiDiagram E j).IsEventuallyConstantFrom r := by
    intro k f
    have hk := leOfHom f
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim f (𝟙 r), CategoryTheory.Functor.map_id]
      infer_instance
    | succ k hk ih =>
      let g : r ⟶ k := homOfLE hk
      let l : k ⟶ k+1 := homOfLE (Nat.le_succ k)
      have := ih g
      have : IsIso ((stablePiDiagram E j).map l) := stable_step E h j k (by omega)
      rw [Subsingleton.elim f (g ≫ l), Functor.map_comp]
      infer_instance
  exact H.isIso_ι_of_isColimit (colimit.isColimit _)

variable (a : Action) (v : IsSpectrum (diagram a))

theorem stage_unique (n : ℕ) (g : CubicalLoop (n+2) (level 2)) :
    ∃! z, Stage a v n g z := by
  let i := excessDegree n
  let r := 2 - tailStart n
  have he : ↥(CubicalLoop (n+2) (level 2)) =
      ↥(CubicalLoop (i+r+2) ((spectrum a v).obj.stage (tailStart n+r))) := by
    change _ = ↥(CubicalLoop (i+r+2) (level (tailStart n+r)))
    have hi : i+r = n := by unfold i r excessDegree tailStart; omega
    have hr : tailStart n+r = 2 := by unfold r tailStart; omega
    rw [hi, hr]
  let b := cast he g
  have hb : HEq g b := (cast_heq he g).symm
  refine ⟨_, ⟨b,hb,rfl⟩, ?_⟩
  rintro _ ⟨c,hc,rfl⟩
  cases eq_of_heq (hc.symm.trans hb)
  rfl

def raise (n : ℕ) (g : Rep n) : CubicalLoop (n+2) (level 2) :=
  mapLoop ((spectrum a v).obj.structureMap 1) (suspendLoop g)

theorem lift_unique (n : ℕ) (g : Rep n) : ∃! z, Lift a v n g z := by
  obtain ⟨z,hz,hu⟩ := stage_unique a v n (raise a v n g)
  refine ⟨z, ⟨_,hz,fun _ => rfl⟩, ?_⟩
  rintro y ⟨b,hb,h⟩
  apply hu
  rwa [show raise a v n g = b from GenLoop.ext _ _ fun w => (h w).symm]


private theorem change_indices (d k n : ℕ) (hd : d = n) (hk : k = 2) :
    ∃ e : Spaces.pi (n+2) (level 2) ≃* Spaces.pi (d+2) (level k),
      ∀ g : CubicalLoop (n+2) (level 2), ∃ b : CubicalLoop (d+2) (level k),
        HEq g b ∧ e (Quotient.mk' g) = Quotient.mk' b := by
  subst d k
  exact ⟨MulEquiv.refl _, fun g => ⟨g, HEq.rfl, rfl⟩⟩

theorem stage_equiv (h : Positive (spectrum a v).obj) (n : ℕ) :
    ∃ e : Spaces.pi (n+2) (level 2) ≃ PiK a v n,
      (∀ p q, e (p*q) = e p + e q) ∧ ∀ g : CubicalLoop (n+2) (level 2), Stage a v n g (e (Quotient.mk' g)) := by
  let E := (spectrum a v).obj
  let i := excessDegree n
  let r := 2 - tailStart n
  have hi : i+r = n := by unfold i r excessDegree tailStart; omega
  have hr : tailStart n+r = 2 := by unfold r tailStart; omega
  obtain ⟨e,he⟩ := change_indices _ _ _ hi hr
  have H := stable_ι E h n r (by omega)
  let j := colimit.ι (stablePiDiagram E n) r
  let f := Equiv.ofBijective j ((ConcreteCategory.isIso_iff_bijective j).mp H)
  refine ⟨e.toEquiv.trans ((Additive.ofMul).trans f), ?_, fun g => ?_⟩
  · intro p q
    change j (Additive.ofMul (e (p*q))) = j (Additive.ofMul (e p)) + j (Additive.ofMul (e q))
    rw [map_mul]
    exact j.hom.map_add _ _
  obtain ⟨b,hb,hg⟩ := he g
  refine ⟨b,hb,?_⟩
  change j (Additive.ofMul (Quotient.mk' b)) = f (Additive.ofMul (e (Quotient.mk' g)))
  rw [hg]
  rfl

theorem representative_equiv (h : Positive (spectrum a v).obj) (n : ℕ) :
    ∃ e : Spaces.pi (n+1) (level 1) ≃ PiK a v n,
      (∀ p q, e (p*q) = e p + e q) ∧ ∀ g : Rep n, Lift a v n g (e (Quotient.mk' g)) := by
  obtain ⟨e,add,he⟩ := stage_equiv a v h n
  refine ⟨(stepEquiv _ h 1 (n+1) (by decide)).trans e, ?_, fun g =>
    ⟨raise a v n g,?_,fun _ => rfl⟩⟩
  · let t := stepEquiv _ h 1 (n+1) (by decide)
    intro p q
    have mult : t (p*q) = t p * t q := by
      refine Quotient.inductionOn₂ p q (fun b c => ?_)
      have hstep (g : Rep n) : t (Quotient.mk' g) = Quotient.mk' (raise a v n g) :=
        congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
      have eq : raise a v n (GenLoop.transAt 0 c b) =
          GenLoop.transAt (Fin.castSucc (0 : Fin (n+1))) (raise a v n c) (raise a v n b) := by
        unfold raise
        erw [suspendLoop_transAt,mapLoop_transAt]
        rfl
      exact (congrArg t (HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := b) (q := c))).trans
        ((hstep _).trans ((congrArg Quotient.mk' eq).trans
          ((HomotopyGroup.mul_spec (p := raise a v n b) (q := raise a v n c)).symm.trans
            (congrArg₂ (· * ·) (hstep b).symm (hstep c).symm))))
    exact (congrArg e mult).trans (add _ _)
  have eq : stepEquiv _ h 1 (n+1) (by decide) (Quotient.mk' g) =
      Quotient.mk' (raise a v n g) :=
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  exact (congrArg (Stage a v n (raise a v n g)) (congrArg e eq)).mpr (he _)

theorem lift_surjective (h : Positive (spectrum a v).obj) (n : ℕ) (z : PiK a v n) :
    ∃ g, Lift a v n g z := by
  obtain ⟨e,_,he⟩ := representative_equiv a v h n
  obtain ⟨x,rfl⟩ := e.surjective z
  exact Quotient.inductionOn x fun g => ⟨g,he g⟩


variable {a v}

open BottSpec Topology

private def chartR : ℝ → ℝ := fun x => orderIsoIooNegOneOne ℝ x

private lemma chartR_open : IsOpenEmbedding chartR :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal).comp
    (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding

private def chartC (z : ℂ) := (chartR z.re, chartR z.im)

private lemma chartC_open : IsOpenEmbedding chartC :=
  (chartR_open.prodMap chartR_open).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding

private def rad (u : I) : ℝ := 2 * u.val - 1

private lemma rad_inj : Function.Injective rad := by
  intro s t h
  apply Subtype.ext
  unfold rad at h
  linarith

private lemma label_finite (s : I) (h : rad s ∈ Set.Ioo (-1 : ℝ) 1) :
    label s = OnePoint.some (standard 0 ((orderIsoIooNegOneOne ℝ).symm ⟨rad s,h⟩)).vec := by
  unfold label circle
  unfold rad at h
  rw [dite_eq_left h]
  rfl

private lemma label_inf (s : I) (h : rad s ∉ Set.Ioo (-1 : ℝ) 1) : label s = ∞ := by
  unfold label circle
  unfold rad at h
  rw [dite_eq_right h]
  rfl

lemma square_finite (s t : I) (z : ℂ) :
    square s t = OnePoint.some z ↔ (rad s,rad t) = chartC z := by
  by_cases hs : rad s ∈ Set.Ioo (-1 : ℝ) 1
  · by_cases ht : rad t ∈ Set.Ioo (-1 : ℝ) 1
    · let e := orderIsoIooNegOneOne ℝ
      have hh (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (r : ℝ) :
          e.symm ⟨x,hx⟩ = r ↔ x = chartR r := by
        rw [OrderIso.symm_apply_eq]
        exact Subtype.ext_iff
      unfold square
      rw [label_finite s hs, label_finite t ht]
      simp [standard, EuclideanSpace.single, Complex.ext_iff, chartC]
      exact and_congr (hh _ hs _) (hh _ ht _)
    · unfold square
      rw [label_inf t ht]
      have hn : rad t ≠ chartR z.im := fun h => ht (h.symm ▸ (orderIsoIooNegOneOne ℝ z.im).property)
      cases label s using OnePoint.rec <;> simp [chartC, hn]
  · unfold square
    rw [label_inf s hs]
    have hn : rad s ≠ chartR z.re := fun h => hs (h.symm ▸ (orderIsoIooNegOneOne ℝ z.re).property)
    simp [chartC, hn]

theorem square_continuous : Continuous (fun p : I × I => square p.1 p.2) := by
  let f := fun p : I × I => square p.1 p.2
  let g := fun p : I × I => (rad p.1,rad p.2)
  have hg : Continuous g := by unfold g rad; fun_prop
  have eq (s : Set S2) (h : ∞ ∉ s) :
      f ⁻¹' s = g ⁻¹' (chartC '' (OnePoint.some ⁻¹' s)) := by
    ext p
    constructor
    · intro hp
      change f p ∈ s at hp
      cases he : f p using OnePoint.rec with
      | infty => exact (h (he ▸ hp)).elim
      | coe z => exact ⟨z,by rw [he] at hp; exact hp, ((square_finite _ _ z).mp he).symm⟩
    · rintro ⟨z,hz,hz'⟩
      change f p ∈ s
      rw [show f p = _ from (square_finite _ _ z).mpr hz'.symm]
      exact hz
  apply continuous_def.mpr
  intro s hs
  by_cases h : ∞ ∈ s
  · apply isClosed_compl_iff.mp
    change IsClosed (f ⁻¹' sᶜ)
    rw [eq _ (by simpa)]
    exact ((hs.1 h).image chartC_open.continuous).isClosed.preimage hg
  · rw [show (fun p : I × I => square p.1 p.2) = f from rfl, eq _ h]
    exact (chartC_open.isOpenMap _ hs.2).preimage hg


lemma square_boundary (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) : square s t = ∞ := by
  cases he : square s t using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hh := (square_finite s t z).mp he
    have hs : rad s ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [show rad s = chartR z.re from congrArg Prod.fst hh]
      exact (orderIsoIooNegOneOne ℝ z.re).property
    have ht : rad t ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [show rad t = chartR z.im from congrArg Prod.snd hh]
      exact (orderIsoIooNegOneOne ℝ z.im).property
    rcases h with rfl|rfl|rfl|rfl <;> first | norm_num [rad] at hs; done | norm_num [rad] at ht

def bottCube (g : C(S2,D)) (hg : g ∞ = D.point) : CubicalLoop 2 D := by
  refine ⟨⟨fun w => g (square (w 0) (w 1)),
    g.continuous.comp (square_continuous.comp (f := fun w : Cube 2 => (w 0,w 1)) ((continuous_apply 0).prodMk
      (continuous_apply 1)))⟩,?_⟩
  rintro w ⟨i,hi⟩
  change g (square (w 0) (w 1)) = D.point
  rw [square_boundary, hg]
  fin_cases i
  · exact hi.imp_right Or.inl
  · exact Or.inr (Or.inr hi)

theorem bott_lift (g : C(S2,D)) (hg : g ∞ = D.point) :
    ∃ (u : PiK a v 2) (b : Rep 2), Lift a v 2 b u ∧
      ∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2) := by
  let b := uncurryCubicalLoop (bottCube g hg)
  exact ⟨_, b, (lift_unique a v 2 b).choose_spec.1, fun _ => rfl⟩

open BundleKSpec

lemma beta_reduced : evaluation ℂ (∞ : S2) beta = 0 := by
  have he : H.dual.rank ∞ = 1 := by
    change (H.part 1).dual.rank = 1
    let W := (H.part 1).F
    change Module.finrank ℂ (W →L[ℂ] ℂ) = 1
    rw [← (LinearMap.toContinuousLinearMap : (W →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (W →L[ℂ] ℂ)).finrank_eq, Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact H.dimension 1
  have hr (E : PlaneBundle ℂ S2) : rankAt ℂ ∞ (ofBundle E) = (E.rank ∞ : ℤ) := by
    change (E.rank ∞ : ℤ) - (↑(0 : ℕ) : ℤ) = _
    simp
  have hz : rankAt ℂ ∞ beta = 0 := by
    rw [beta, map_sub, hr, hr, he]
    exact sub_self _
  change rankAt ℂ ∞ beta • ofBundle (PlaneBundle.trivial ℂ Unit 1) = 0
  rw [hz, zero_smul]


section Completion
open PowerSpec StableGrass
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

abbrev Planes (X : Type) [TopologicalSpace X] := Quotient (classes X M)
abbrev Loops (X : Type) [TopologicalSpace X] := Quotient (classes X L)

/-- Forming the Grothendieck group once on either side of an additive
classification of actual bundles gives the same group. Only equality in
K-theory is needed in the reverse direction of that classification. -/
theorem extend_completion (hs : BundleGroup.completionType.{0,0})
    {P G : Type} [AddCommMonoid P] [AddCommGroup G]
    (r : PlaneBundle ℂ X → P) (onto : Function.Surjective r)
    (iso : ∀ {E F : PlaneBundle ℂ X}, E.Iso F → r E = r F)
    (sum : ∀ E F, r (E.sum F) = r E + r F)
    (reflects : ∀ E F, r E = r F → ofBundle E = ofBundle F)
    (F : P →+ G) (gen : ∀ y, ∃ b c, y = F b - F c)
    (stab : ∀ b c, F b = F c → ∃ d, b + d = c + d) :
    ∃ e : K0 X ≃+ G, ∀ E, e (ofBundle E) = F (r E) := by
  obtain ⟨plus,_,_,univ⟩ := hs (X := X)
  obtain ⟨f,hf,_⟩ := univ (fun E => F (r E))
    (fun h => congrArg F (iso h)) (fun E B => by rw [sum, map_add])
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨b,c,rfl⟩ := gen y
    obtain ⟨B,rfl⟩ := onto b
    obtain ⟨C,rfl⟩ := onto c
    exact ⟨ofBundle B - ofBundle C, by rw [map_sub, hf, hf]⟩
  have ker : ∀ z, f z = 0 → z = 0 := by
    intro z
    induction z using Quotient.inductionOn with
    | _ p =>
      obtain ⟨B,C⟩ := p
      have hd : mk (B,C) = ofBundle B - ofBundle C := by
        rw [sub_eq_add_neg]
        exact Quotient.sound (.diff B C : Rel (B,C) _)
      change f (mk (B,C)) = 0 → mk (B,C) = 0
      rw [hd, map_sub, hf, hf, sub_eq_zero, sub_eq_zero]
      intro h
      obtain ⟨d,hd⟩ := stab _ _ h
      obtain ⟨D,rfl⟩ := onto d
      have he := reflects (B.sum D) (C.sum D) (by rw [sum, sum, hd])
      rw [plus, plus] at he
      exact add_right_cancel he
  have inj : Function.Injective f := fun x y h =>
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
  exact ⟨AddEquiv.ofBijective f ⟨inj,surj⟩,hf⟩

def DisplaysPlane (E : PlaneBundle ℂ X) (g : C(X,M)) : Prop :=
  ∃ N, ∃ j : Emb E N, Single j g

/-- The unstable geometric statements needed before taking differences. -/
structure PlaneClassification (X : Type) [TopologicalSpace X] : Prop where
  exists_map : ∀ E : PlaneBundle ℂ X, ∃ g, DisplaysPlane E g
  exists_bundle : ∀ g : C(X,M), ∃ E, DisplaysPlane E g
  independent : ∀ (E F : PlaneBundle ℂ X) g k, DisplaysPlane E g → DisplaysPlane F k →
    E.Iso F → g.Homotopic k
  reflects : ∀ (E F : PlaneBundle ℂ X) g k, DisplaysPlane E g → DisplaysPlane F k →
    g.Homotopic k → ofBundle E = ofBundle F
  block_sum : ∀ (E F : PlaneBundle ℂ X) (g k l : C(X,M)), DisplaysPlane E g → DisplaysPlane F k →
    (∀ x, PowerSpec.atLabel (X := sphere 0) (l x) true =
      (PowerSpec.atLabel (X := sphere 0) (g x) true).map (PowerSpec.block 0) ⊔
      (PowerSpec.atLabel (X := sphere 0) (k x) true).map (PowerSpec.block 1)) →
    DisplaysPlane (E.sum F) l

theorem compare_assembly
    (f : Assembly (sphere 0)) (hf : Completes.{0} f) (hc : FinCW X)
    (h : PlaneClassification X) :
    ∃ _ : AddCommGroup (Loops X),
      (∀ b c : C(X,L), ∃ d : C(X,L),
        (∀ x, asPath (d x) = (asPath (b x)).trans (asPath (c x))) ∧
        Quotient.mk (classes X L) d = Quotient.mk _ b + Quotient.mk _ c) ∧
      ∃ e : K0 X ≃+ Loops X, ∀ E g, DisplaysPlane E g →
        e (ofBundle E) = Quotient.mk _ (f.hom.comp g) := by
  obtain ⟨cw,fin⟩ := hc
  let := cw
  let : Finite (Σ n, P202.Cellular.Cell X n) := fin
  obtain ⟨P,G,addB,addL,F,ha,gen,stab⟩ := hf X
  let := P
  let := G
  choose b hb using h.exists_map
  let r : PlaneBundle ℂ X → Planes X := fun E => Quotient.mk _ (b E)
  have ident (E g) (hg : DisplaysPlane E g) : r E = Quotient.mk _ g := by
    exact Quotient.sound (h.independent _ _ _ _ (hb E) hg (BundleGroup.isoRefl E))
  have surj : Function.Surjective r := by
    rintro ⟨g⟩
    obtain ⟨E,hg⟩ := h.exists_bundle g
    exact ⟨E,ident E g hg⟩
  have sum (E B) : r (E.sum B) = r E + r B := by
    obtain ⟨l,hl,he⟩ := addB (b E) (b B)
    exact (ident _ l (h.block_sum _ _ _ _ _ (hb E) (hb B) hl)).trans he
  obtain ⟨e,he⟩ := extend_completion BundleGroup.completion r surj
    (fun i => Quotient.sound (h.independent _ _ _ _ (hb _) (hb _) i)) sum
    (fun E B p => h.reflects _ _ _ _ (hb E) (hb B) (Quotient.exact p))
    F gen (fun _ _ => (stab _ _).mp)
  refine ⟨G,addL,e,fun E g hg => ?_⟩
  rw [he, ident E g hg, ha]


open GrassSpec (pad)
open BundleGroup (join Good)
open Transport (proj_cont taut)
variable {n p : ℕ}
abbrev CV (n : ℕ) := Fin n → ℂ

def padLinear (n : ℕ) : CV n →ₗ[ℂ] PowerSpec.Vec where
  toFun := pad
  map_add' := by intros; funext i; simp [pad]; split <;> simp
  map_smul' := by intros; funext i; simp [pad]

def interleave (n p : ℕ) : CV n × CV p →ₗ[ℂ] CV (2*(n+p)) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp
    (((PowerSpec.block 0).comp (padLinear n)).coprod ((PowerSpec.block 1).comp (padLinear p)))

lemma interleave_pad (z : CV n × CV p) :
    pad (interleave n p z) = PowerSpec.block 0 (pad z.1) + PowerSpec.block 1 (pad z.2) := by
  funext i
  by_cases hi : i < 2*(n+p)
  · rw [pad,dite_eq_left hi]; rfl
  · have h : ¬ i / 2 < n := by omega
    have k : ¬ i / 2 < p := by omega
    simp [pad,hi,PowerSpec.block,h,k]

lemma interleave_inj : Function.Injective (interleave n p) := by
  intro x y he
  have h := congrArg pad he
  rw [interleave_pad,interleave_pad] at h
  apply Prod.ext
  · funext i
    simpa [PowerSpec.block,pad, Nat.mul_div_cancel_left, Nat.mul_mod_right] using congrFun h (2*i.val)
  · funext i
    have hd : (2*i.val+1)/2 = i.val := by omega
    have hm : (2*i.val+1)%2 = 1 := by omega
    simpa [PowerSpec.block,pad,hd,hm] using congrFun h (2*i.val+1)

variable {E F : PlaneBundle ℂ X}

def sumEmb (j : Emb E n) (k : Emb F p) : Emb (E.sum F) (2*(n+p)) where
  i x := (interleave n p).comp (((j.i x).prodMap (k.i x)).comp
    (join E F x).symm.toLinearMap)
  inj x := interleave_inj.comp
    ((Function.Injective.prodMap (j.inj x) (k.inj x)).comp (join E F x).symm.injective)
  cont := by
    let B := E.sum F
    have h := (BundleGroup.parts E F _ (proj_cont B) _).mp (taut B)
    exact (interleave n p).continuous_of_finiteDimensional.comp
      ((j.cont.comp h.1).prodMk (k.cont.comp h.2))

omit [CompactSpace X] [T2Space X] in
lemma block_sum (g k l : C(X,M)) (hg : DisplaysPlane E g) (hk : DisplaysPlane F k)
    (hl : ∀ x, PowerSpec.atLabel (X := sphere 0) (l x) true =
      (PowerSpec.atLabel (X := sphere 0) (g x) true).map (PowerSpec.block 0) ⊔
      (PowerSpec.atLabel (X := sphere 0) (k x) true).map (PowerSpec.block 1)) :
    DisplaysPlane (E.sum F) l := by
  obtain ⟨n,j,hj⟩ := hg
  obtain ⟨p,b,hb⟩ := hk
  refine ⟨_,sumEmb j b,fun x => ?_⟩
  rw [hl]
  ext z
  change z ∈ (_ ⊔ _ : Submodule ℂ PowerSpec.Vec) ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨s,rfl⟩ := (Set.ext_iff.mp (hj x) u).mp hu
    obtain ⟨t,rfl⟩ := (Set.ext_iff.mp (hb x) v).mp hv
    refine ⟨join E F x (s,t),?_⟩
    change pad (interleave n p ((j.i x).prodMap (b.i x)
      ((join E F x).symm (join E F x (s,t))))) = _
    rw [LinearEquiv.symm_apply_apply,interleave_pad]
    rfl
  · rintro ⟨w,rfl⟩
    let y := (join E F x).symm w
    refine ⟨_,⟨_,(Set.ext_iff.mp (hj x) _).mpr ⟨y.1,rfl⟩,rfl⟩,
      _,⟨_,(Set.ext_iff.mp (hb x) _).mpr ⟨y.2,rfl⟩,rfl⟩,?_⟩
    exact (interleave_pad (j.i x y.1,b.i x y.2)).symm

lemma has_embedding (E : PlaneBundle ℂ X) :
    ∃ n, Nonempty (Emb E n) := by
  obtain ⟨n,⟨r⟩⟩ := BundleGroup.realization E
  exact ⟨n,⟨⟨r.i, fun x => (Function.LeftInverse.injective (r.left x)),
    r.ci _ (proj_cont E) _ (taut E)⟩⟩⟩

end Completion

abbrev ku := spectrum Configuration.act Configuration.valid

theorem ku_positive : Positive ku.obj := Assembly.ku_positive

theorem ku_lift (n : ℕ) (z : Sequential.stableGroup ku n) :
    ∃ g, Lift Configuration.act Configuration.valid n g z :=
  lift_surjective _ _ ku_positive n z

open PowerSpec (sphere M L)
open AssemblySpec (coords)

def loopsOf {B C : BasedSpace.{0}} (f : B ≃ₜ C) (h : f B.point = C.point) :
    loops B → loops C := fun p =>
  ⟨⟨fun t => f (asPath p t), f.continuous.comp (asPath p).continuous⟩,
    by change f (asPath p 0) = _; rw [Path.source,h],
    by change f (asPath p 1) = _; rw [Path.target,h]⟩

theorem loopsOf_cont {B C : BasedSpace.{0}} (f : B ≃ₜ C) (h : f B.point = C.point) :
    Continuous (loopsOf (B := B) (C := C) f h) := by
  have he : Continuous (fun p : loops B × I => asPath p.1 p.2) :=
    (continuous_eval : Continuous (fun p : Path B.point B.point × I => p.1 p.2))
  exact continuous_induced_rng.mpr (ContinuousMap.curry
    (⟨_,f.continuous.comp he⟩ : C(loops B × I,C))).continuous

def loopsHomeo {B C : BasedSpace.{0}} (f : B ≃ₜ C) (h : f B.point = C.point) :
    loops B ≃ₜ loops C where
  toFun := loopsOf (B := B) (C := C) f h
  invFun := loopsOf (B := C) (C := B) f.symm (f.symm_apply_eq.mpr h.symm)
  left_inv _ := loop_ext fun _ => f.symm_apply_apply _
  right_inv _ := loop_ext fun _ => f.apply_symm_apply _
  continuous_toFun := loopsOf_cont _ _
  continuous_invFun := loopsOf_cont _ _

open Classical in
theorem at_single (f : PowerSpec.Assembly (sphere 0)) (hf : PowerSpec.IsAssembly f)
    (c : M) (t : I) (y : sphere 1) (hy : y ≠ (sphere 1).point) :
    PowerSpec.atLabel (X := sphere 1) (asPath (f c) t) y =
      if suspMk (sphere 0) t true = y then PowerSpec.atLabel (X := sphere 0) c true else ⊥ := by
  induction c using Quotient.inductionOn with
  | _ r =>
    erw [hf r t]
    change PowerSpec.fiber (PowerSpec.relabel (Y := sphere 1) (suspMk (sphere 0) t) r) y =
      if _ then PowerSpec.fiber r true else ⊥
    have hn : suspMk (sphere 0) t false ≠ y :=
      fun h => hy (h.symm.trans (suspMk_eq_point (Or.inr (Or.inr rfl))))
    have ht : (true : sphere 0) ≠ (sphere 0).point := by change (true : Bool) ≠ false; decide
    split
    next h =>
      unfold PowerSpec.fiber
      congr 1
      ext z
      constructor
      · rintro ⟨i,_,hi,hz⟩
        change suspMk (sphere 0) t (r.2.2.label i) = y at hi
        refine ⟨i,ht,?_,hz⟩
        cases hu : r.2.2.label i
        · rw [hu] at hi
          exact (hn hi).elim
        · rfl
      · rintro ⟨i,_,hi,hz⟩
        refine ⟨i,hy,?_,hz⟩
        change suspMk (sphere 0) t (r.2.2.label i) = y
        rw [hi]
        exact h
    next h =>
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro z ⟨i,_,hi,_⟩
      change suspMk (sphere 0) t (r.2.2.label i) = y at hi
      cases hi2 : r.2.2.label i <;> rw [hi2] at hi <;> contradiction

def RespectsAddition (h : L ≃ₜ D) : Prop :=
  ∀ p q : L, asPath (h ((asPath p).trans (asPath q))) =
    (asPath (h p)).trans (asPath (h q))

theorem chart_exists (f : PowerSpec.Assembly (sphere 0)) (hf : PowerSpec.IsAssembly f) :
    ∃ e h, RespectsAddition h ∧ Chart e h f := by
  obtain ⟨s,hs⟩ := Assembly.sphere_chart 0
  obtain ⟨t,ht⟩ := Assembly.chart_homeo s hs
  obtain ⟨e⟩ := Assembly.enumerate (n := 1) (by decide)
  let F : level 1 ≃ₜ AssemblySpec.Fixed 1 := Assembly.homeo e t (ht ∞)
  have hp : F (level 1).point = (AssemblySpec.Fixed 1).point :=
    (Assembly.identify e t (ht ∞)).point_eq
  let h := loopsHomeo (B := AssemblySpec.Fixed 1) (C := level 1) F.symm
    (F.symm_apply_eq.mpr hp.symm)
  refine ⟨e,h,?_,loop_ext (fun _ => F.symm_apply_eq.mpr hp.symm),?_⟩
  · intro p q
    apply Path.ext
    funext t
    change F.symm (((asPath p).trans (asPath q)) t) =
      ((asPath (h p)).trans (asPath (h q))) t
    rw [Path.trans_apply,Path.trans_apply]
    split <;> rfl
  intro c r x
  have h0 : s (OnePoint.some 0) = (true : sphere 0) := by
    have hn : s (OnePoint.some 0) ≠ (false : sphere 0) :=
      fun he => OnePoint.coe_ne_infty _ (s.injective (he.trans hs.symm))
    exact Bool.eq_true_of_not_eq_false hn
  have h1 : t (label r) = suspMk (sphere 0) r true := by
    have hr := Assembly.chart_act s hs r (OnePoint.some 0)
    rw [h0] at hr
    rw [ht, ← hr]
    congr 1
    unfold label
    cases circle 0 r using OnePoint.rec with
    | infty => rfl
    | coe p =>
      rw [Configuration.sphereAct_some]
      simp [ConfigurationSpec.translate]
  have hn : t (OnePoint.some x) ≠ (sphere 1).point :=
    fun he => OnePoint.coe_ne_infty _ (t.injective (he.trans (ht ∞).symm))
  have h2 : F (asPath (h (f c)) r) = asPath (f c) r := F.apply_symm_apply _
  erw [← Assembly.at_encode e t (ht ∞) (asPath (h (f c)) r) x]
  change PowerSpec.atLabel (X := sphere 1) (F (asPath (h (f c)) r)) (t (OnePoint.some x)) = _
  rw [h2,at_single f hf c r _ hn, ← h1]
  split
  next he => rw [ite_eq_left (t.injective he)]
  next he => rw [ite_eq_right (fun h => he (congrArg t h))]


theorem completed_chart :
    ∃ (f : PowerSpec.Assembly (sphere 0)) (e : ℕ ≃ Exps 1) (h : L ≃ₜ D),
      PowerSpec.IsAssembly f ∧ PowerSpec.Completes.{0} f ∧ RespectsAddition h ∧ Chart e h f := by
  obtain ⟨f,hf,hc⟩ := Assembly.completion.{0}
  obtain ⟨e,h,he⟩ := chart_exists f hf
  exact ⟨f,e,h,hf,hc,he⟩

section Virtual
open StableGrass
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : PowerSpec.Assembly (sphere 0)) (h : L ≃ₜ D)

def backward (g : C(X,D)) : C(X,L) :=
  (⟨h.symm,h.symm.continuous⟩ : C(D,L)).comp g

def forward (b : C(X,L)) : C(X,D) :=
  (⟨h,h.continuous⟩ : C(L,D)).comp b

@[simp] lemma back_forw (b : C(X,L)) : backward h (forward h b) = b :=
  ContinuousMap.ext fun _ => h.symm_apply_apply _

@[simp] lemma forw_back (g : C(X,D)) : forward h (backward h g) = g :=
  ContinuousMap.ext fun _ => h.apply_symm_apply _

def represents : Test := fun X _ a g =>
  ∃ (E B : PlaneBundle ℂ X) (b c : C(X,M)),
    DisplaysPlane E b ∧ DisplaysPlane B c ∧ a = ofBundle E - ofBundle B ∧
    (PowerAssembly.concatenate (backward h g) (f.hom.comp c)).Homotopic (f.hom.comp b)

lemma display_pull (p : C(Y,X)) {E : PlaneBundle ℂ X} {g : C(X,M)} (hg : DisplaysPlane E g) :
    DisplaysPlane (E.pullback p) (g.comp p) := by
  obtain ⟨N,j,hj⟩ := hg
  exact ⟨N,j.pull p,fun y => hj (p y)⟩

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

theorem represents_pull (p : C(Y,X)) (q : K0 X →+ K0 Y) (hq : BundleGroup.Pulls p q)
    (a : K0 X) (g : C(X,D)) (hg : represents f h X a g) :
    represents f h Y (q a) (g.comp p) := by
  obtain ⟨E,B,b,c,hb,hc,rfl,H⟩ := hg
  exact ⟨_,_,_,_,display_pull p hb,display_pull p hc, by rw [map_sub,hq,hq],
    H.comp (.refl p)⟩

abbrev cl (b : C(X,L)) : Loops X := Quotient.mk _ b

def Compat [AddCommGroup (Loops X)] (e : K0 X ≃+ Loops X) : Prop :=
  (∀ b c : C(X,L), cl (PowerAssembly.concatenate b c) = cl b + cl c) ∧
  (∀ E b, DisplaysPlane E b → e (ofBundle E) = cl (f.hom.comp b))

theorem compatible (hf : PowerSpec.Completes.{0} f) (hc : FinCW X)
    (u : PlaneClassification X) :
    ∃ _ : AddCommGroup (Loops X), ∃ e : K0 X ≃+ Loops X, Compat f e := by
  obtain ⟨G,add,e,he⟩ := compare_assembly f hf hc u
  refine ⟨G,e,?_,he⟩
  intro b c
  obtain ⟨d,hd,hd'⟩ := add b c
  have eq : d = PowerAssembly.concatenate b c := ContinuousMap.ext hd
  exact eq ▸ hd'

variable [AddCommGroup (Loops X)] (e : K0 X ≃+ Loops X)

theorem represents_iff (he : Compat f e) (u : PlaneClassification X)
    (a : K0 X) (g : C(X,D)) :
    represents f h X a g ↔ e a = cl (backward h g) := by
  constructor
  · rintro ⟨E,B,b,c,hb,hc,rfl,H⟩
    have hh : cl (PowerAssembly.concatenate (backward h g) (f.hom.comp c)) =
        cl (f.hom.comp b) := Quotient.sound H
    erw [he.1] at hh
    erw [map_sub,he.2 _ _ hb,he.2 _ _ hc,← hh,add_sub_cancel_right]
  · intro ha
    obtain ⟨E,n,hn⟩ := BundleGroup.normal a
    obtain ⟨b,hb⟩ := u.exists_map E
    obtain ⟨c,hc⟩ := u.exists_map (PlaneBundle.trivial ℂ X n)
    refine ⟨_,_,_,_,hb,hc,hn,?_⟩
    have hh : cl (PowerAssembly.concatenate (backward h g) (f.hom.comp c)) =
        cl (f.hom.comp b) := by
      erw [he.1,← ha,hn,map_sub,he.2 _ _ hb,he.2 _ _ hc,sub_add_cancel]
    exact Quotient.exact hh

theorem represents_add (he : Compat f e) (u : PlaneClassification X) (ht : RespectsAddition h)
    (a b : K0 X) (g k l : C(X,D)) (hg : represents f h X a g) (hk : represents f h X b k)
    (hl : ∀ x, asPath (l x) = (asPath (g x)).trans (asPath (k x))) :
    represents f h X (a+b) l := by
  have eq : backward h l = PowerAssembly.concatenate (backward h g) (backward h k) := by
    apply ContinuousMap.ext
    intro x
    apply h.injective
    change h (h.symm (l x)) = h ((asPath (h.symm (g x))).trans (asPath (h.symm (k x))))
    rw [h.apply_symm_apply]
    exact (hl x).trans (by simpa using (ht (h.symm (g x)) (h.symm (k x))).symm)
  rw [represents_iff f h e he u] at hg hk ⊢
  rw [map_add,hg,hk,eq,he.1]

theorem represents_surj (he : Compat f e) (u : PlaneClassification X) (a : K0 X) :
    ∃ g, represents f h X a g := by
  obtain ⟨b,hb⟩ := Quotient.mk_surjective (e a)
  exact ⟨forward h b,(represents_iff f h e he u _ _).mpr (by rw [back_forw]; exact hb.symm)⟩

theorem represents_all (he : Compat f e) (u : PlaneClassification X) (g : C(X,D)) :
    ∃ a, represents f h X a g := by
  obtain ⟨a,ha⟩ := e.surjective (cl (backward h g))
  exact ⟨a,(represents_iff f h e he u _ _).mpr ha⟩

theorem represents_eq (he : Compat f e) (u : PlaneClassification X)
    (a b : K0 X) (g k : C(X,D)) (hg : represents f h X a g)
    (hk : represents f h X b k) : a = b ↔ g.Homotopic k := by
  rw [represents_iff f h e he u] at hg hk
  constructor
  · rintro rfl
    have H : (backward h g).Homotopic (backward h k) := Quotient.exact (hg.symm.trans hk)
    have hh : (forward h (backward h g)).Homotopic (forward h (backward h k)) :=
      (ContinuousMap.Homotopic.refl (⟨h,h.continuous⟩ : C(L,D))).comp H
    simpa only [forw_back] using hh
  · intro H
    apply e.injective
    rw [hg,hk]
    exact Quotient.sound ((ContinuousMap.Homotopic.refl (⟨h.symm,h.symm.continuous⟩ : C(D,L))).comp H)

theorem represents_bundle (he : Compat f e) (u : PlaneClassification X)
    (E : PlaneBundle ℂ X) (b : C(X,M)) (hb : DisplaysPlane E b) :
    represents f h X (ofBundle E) (forward h (f.hom.comp b)) := by
  erw [represents_iff f h e he u,back_forw]
  exact he.2 E b hb

theorem represents_hom (he : Compat f e) (u : PlaneClassification X)
    (a : K0 X) (g k : C(X,D)) (hg : represents f h X a g) (H : g.Homotopic k) :
    represents f h X a k := by
  obtain ⟨b,hb⟩ := represents_all f h e he u k
  rw [(represents_eq f h e he u a b g k hg hb).mpr H]
  exact hb

theorem represents_zero (he : Compat f e) (u : PlaneClassification X) (hp : h L.point = D.point) :
    represents f h X 0 (ContinuousMap.const X D.point) := by
  rw [represents_iff f h e he u,map_zero]
  let b := backward h (ContinuousMap.const X D.point)
  have hd (x : X) : b x = L.point := h.symm_apply_eq.mpr hp.symm
  have hi : PowerAssembly.concatenate b b = b := by
    refine ContinuousMap.ext fun x => loop_ext fun t => ?_
    change ((asPath (b x)).trans (asPath (b x))) t = asPath (b x) t
    rw [hd,Path.trans_apply]
    split <;> rfl
  apply add_right_cancel (b := cl b)
  rw [zero_add,← he.1,hi]

theorem represents_based (he : Compat f e) (u : PlaneClassification X) (hp : h L.point = D.point)
    (x : X) (hx : Vertex x) (a : K0 X) :
    evaluation ℂ x a = 0 ↔ ∃ g, represents f h X a g ∧ g x = D.point := by
  let p := ContinuousMap.const X x
  have hpull : BundleGroup.Pulls p (Products.pb p) := Products.pb_of p
  have hz := represents_zero f h e he u hp
  constructor
  · intro ha
    obtain ⟨g,hg⟩ := represents_surj f h e he u a
    have hc := represents_pull f h p _ hpull a g hg
    have hh := (represents_eq f h e he u _ _ _ _ hc hz).mp (BottProduct.constantZero x a ha)
    obtain ⟨H⟩ := hh
    let path : C(I,D) := ⟨fun t => H (t,x),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨k,K,hk⟩ := extendAt hx g path (H.apply_zero x)
    exact ⟨k,represents_hom f h e he u a g k hg ⟨K⟩,
      (K.apply_one x).symm.trans ((hk 1).trans (H.apply_one x))⟩
  · rintro ⟨g,hg,heq⟩
    apply BottProduct.zeroConstant
    apply (represents_eq f h e he u _ _ _ _ (represents_pull f h p _ hpull a g hg) hz).mpr
    rw [show g.comp p = ContinuousMap.const X D.point from ContinuousMap.ext fun _ => heq]

end Virtual
section BasedLoops
open StableGrass
variable {X : Type} [TopologicalSpace X] {x : X}

private lemma loop_family {Z : Type} [TopologicalSpace Z] (p : Z → D)
    (hp : Continuous (fun z : Z × I => asPath (p z.1) z.2)) : Continuous p :=
  continuous_induced_rng.mpr (⟨_,hp⟩ : C(Z × I,level 1)).curry.continuous

private lemma loop_eval : Continuous (fun z : D × I => asPath z.1 z.2) :=
  (continuous_eval : Continuous (fun z : Path (level 1).point (level 1).point × I => z.1 z.2))

def delay (g : C(X,D)) : C(X,D) :=
  ⟨fun y => (asPath (g y)).trans (Path.refl _),
    Path.continuous_trans.comp (g.continuous.prodMk continuous_const)⟩

lemma delay_rel (g : C(X,D)) (hg : g x = D.point) : (delay g).HomotopicRel g {x} := by
  let H (p : D) := Path.Homotopy.transRefl (asPath p)
  let F (w : I × X) : D :=
    ⟨⟨fun t => H (g w.2) (w.1,t), (H (g w.2)).continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H (g w.2)).source w.1,(H (g w.2)).target w.1⟩
  have hf : Continuous F := by
    apply loop_family
    let r := Path.Homotopy.transRefl Path.id
    exact loop_eval.comp ((g.continuous.comp continuous_fst.snd).prodMk
      (r.continuous.comp (continuous_fst.fst.prodMk continuous_snd)))
  refine ⟨⟨⟨⟨F,hf⟩,fun y => loop_ext fun t => (H (g y)).apply_zero t,
    fun y => loop_ext fun t => (H (g y)).apply_one t⟩,?_⟩⟩
  intro s y hy; have hxy : y = x := hy; subst y
  apply loop_ext
  intro t
  change H (g x) (s,t) = ((asPath (g x)).trans (Path.refl _)) t
  rw [hg,Path.trans_apply]
  split <;> rfl

/-- A free homotopy between maps to a loop space can be made based at a CW vertex.
Compose with the reversed basepoint loop at each time, then contract the
resulting backtrack at the vertex by extension in the path space. -/
lemma based_of_free [T2Space X] (hx : Vertex x) (g k : C(X,D))
    (hg : g x = D.point) (hk : k x = D.point) (H : g.Homotopic k) :
    g.HomotopicRel k {x} := by
  obtain ⟨H⟩ := H
  let p : C(I,D) := ⟨fun s => H (s,x),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have p0 : p 0 = D.point := (H.apply_zero x).trans hg
  have p1 : p 1 = D.point := (H.apply_one x).trans hk
  let P : C(X,C(I,D)) := ContinuousMap.curry (⟨fun z : X × I =>
    (asPath (H (z.2,z.1))).trans (asPath (p z.2)).symm, Path.continuous_trans.comp
      ((H.continuous.comp continuous_swap).prodMk
        (Path.continuous_symm.comp (p.continuous.comp continuous_snd)))⟩ : C(X × I,D))
  let R (s) := (Path.Homotopy.reflTransSymm (asPath (p s))).symm
  let F (w : I × I) : D :=
    ⟨⟨fun t => R w.2 (w.1,t), (R w.2).continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (R w.2).source w.1,(R w.2).target w.1⟩
  have hf : Continuous F := by
    apply loop_family
    let r := (Path.Homotopy.reflTransSymm Path.id).symm
    exact loop_eval.comp ((p.continuous.comp continuous_fst.snd).prodMk
      (r.continuous.comp (continuous_fst.fst.prodMk continuous_snd)))
  obtain ⟨Q,L,hl⟩ := extendAt hx P (⟨F,hf⟩ : C(I × I,D)).curry
    (ContinuousMap.ext fun s => loop_ext fun t => (R s).apply_zero t)
  have tr (u s : I) : L (u,x) s = F (u,s) := congrArg (fun b : C(I,D) => b s) (hl u)
  let q (s : I) : C(X,D) := ⟨fun y => Q y s,Q.continuous.eval continuous_const⟩
  have side (s : I) (b : C(X,D)) (h : ∀ y, H (s,y) = b y) (hs : p s = D.point) :
      (delay b).HomotopicRel (q s) {x} := by
    refine ⟨⟨⟨⟨fun w => L w s,L.continuous.eval continuous_const⟩,?_,?_⟩,?_⟩⟩
    · intro y
      change L (0,y) s = _
      rw [L.apply_zero]
      change (asPath (H (s,y))).trans (asPath (p s)).symm = (asPath (b y)).trans (Path.refl _)
      rw [h,hs]
      rfl
    · intro y
      exact congrArg (fun a : C(I,D) => a s) (L.apply_one y)
    · intro u y hy; have hxy : y = x := hy; subst y
      change L (u,x) s = _
      rw [tr]
      apply loop_ext
      intro t
      change R s (u,t) = ((asPath (b x)).trans (Path.refl _)) t
      rw [← h x,show H (s,x) = p s from rfl]
      unfold R
      rw [hs,Path.trans_apply]
      split <;> rfl
  have qe (s : I) : q s x = D.point := by
    change Q x s = _
    rw [← L.apply_one,tr]
    exact loop_ext fun t => (R s).apply_one t
  have mid : (q 0).HomotopicRel (q 1) {x} := by
    refine ⟨⟨⟨⟨fun w => Q w.2 w.1,(Q.continuous.comp continuous_snd).eval continuous_fst⟩,
      fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    intro s y hy; have hxy : y = x := hy; subst y
    exact (qe s).trans (qe 0).symm
  exact (delay_rel g hg).symm.trans ((side 0 g H.apply_zero p0).trans
    (mid.trans ((side 1 k H.apply_one p1).symm.trans (delay_rel k hk))))

end BasedLoops
open StableGrass

def AllPlanes (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (E : PlaneBundle ℂ X) n (j : Emb E n), ∃ g, Single j g

theorem classify {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : PowerSpec.Assembly (sphere 0)) (hf : PowerSpec.Completes.{0} f)
    (h : L ≃ₜ D) (ht : RespectsAddition h) (hp : h L.point = D.point)
    (hc : FinCW X) (u : PlaneClassification X) (hs : AllPlanes X) :
    Classifies (represents f h) (forward h f.hom) X := by
  obtain ⟨G,e,he⟩ := compatible f hf hc u
  let := G
  refine ⟨represents_surj f h e he u,represents_all f h e he u,
    represents_eq f h e he u,represents_hom f h e he u,?_,?_,?_,?_⟩
  · intro E
    obtain ⟨n,⟨j⟩⟩ := has_embedding E
    exact ⟨⟨n,j,hs E n j⟩,fun N J => ⟨hs E N J, fun g hg =>
      represents_bundle f h e he u E g ⟨N,J,hg⟩⟩⟩
  · exact fun a b g k hg hk l => represents_add f h e he u ht a b g k l hg hk
  · intro Y _ _ _ _ p q hq
    exact represents_pull f h p q hq
  · intro x hx
    refine ⟨fun a => (represents_based f h e he u hp x hx a.val).mp a.property,
      fun a g hg hg' => (represents_based f h e he u hp x hx a).mpr ⟨g,hg,hg'⟩,?_⟩
    intro a b g k hg hk pg pk
    exact (represents_eq f h e he u a b g k hg hk).trans
      ⟨based_of_free hx g k pg pk,fun H => H.homotopic⟩

theorem comparison_of_planes (geom : ∀ (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X], FinCW X → PlaneClassification X ∧ AllPlanes X) :
    ∃ R, Comparison R := by
  obtain ⟨U,w,hU,clU⟩ := StableGrass.representation.{0}
  obtain ⟨f,e,h,hf,hc,ht,hch⟩ := completed_chart
  refine ⟨represents f h,U,w,f,e,h,hU,hf,hc,hch,?_⟩
  intro X _ _ _ hx
  exact ⟨(clU X hx).1,(clU X hx).2,classify f hc h ht hch.1 hx (geom X hx).1 (geom X hx).2⟩

section Grassmannian
open JointTopology.Bundles.Frames JointTopology.Bundles.Grass
open PowerAssembly (dot Bdd)
open scoped ComplexConjugate
variable {r N : ℕ}

abbrev underlying (c : M) := PowerSpec.atLabel (X := sphere 0) c true

theorem underlying_injective : Function.Injective underlying := by
  intro c d hd
  apply PowerAssembly.at_injective (X := sphere 0)
  funext b
  cases b
  · exact (PowerAssembly.at_point c).trans (PowerAssembly.at_point d).symm
  · exact hd

theorem columns_span (a : Stiefel ℂ r ↑N) :
    Submodule.span ℂ (Set.range (columns a)) = LinearMap.range a.eval := by
  have h : columns a = a.eval ∘ Pi.basisFun ℂ (Fin r) := by
    funext i
    simp [columns]
  rw [h,Set.range_comp,← Submodule.map_span,Module.Basis.span_eq,Submodule.map_top]

lemma dot_pairing (v w : PowerSpec.Vec) (n : ℕ) :
    dot n v w = pairing (n := n) (fun i => v i.val) (fun i => w i.val) := by
  unfold dot
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

def frame (a : Stiefel ℂ r ↑N) : PowerSpec.Frame r N where
  vec := columns a
  bound := by
    obtain ⟨m,hm,hz,_⟩ := a.orth
    intro i k hk
    exact hz _ k ((WithTop.coe_le_coe.mp hm).trans hk)
  orth := by
    obtain ⟨m,hm,hz,hp⟩ := a.orth
    intro i j
    change dot N (columns a i) (columns a j) = _
    unfold columns
    have hmn : m ≤ N := WithTop.coe_le_coe.mp hm
    rw [PowerAssembly.dot_extend hmn (hz _),dot_pairing]
    rw [hp]
    by_cases h : i = j <;> simp [pairing,Pi.single_apply,h,eq_comm]

def onFrames (a : Stiefel ℂ r ↑N) : M :=
  PowerSpec.proj _ ⟨r,N,fun _ => true,frame a⟩

theorem onFrames_cont : Continuous (onFrames (r := r) (N := N)) := by
  let F := fun a : Stiefel ℂ r ↑N =>
    (⟨fun _ => true,frame a⟩ : PowerSpec.Stage (sphere 0) r N)
  have cc : Continuous (columns : Stiefel ℂ r ↑N → _) := continuous_induced_dom
  have : FirstCountableTopology (Stiefel ℂ r ↑N) :=
    (show IsInducing (columns : Stiefel ℂ r ↑N → _) from ⟨rfl⟩).firstCountableTopology
  have hf := PowerAssembly.stage_cont F continuous_const
    (fun i => (continuous_apply i).comp cc)
  exact continuous_quotient_mk'.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp hf))

theorem onFrames_space (a : Stiefel ℂ r ↑N) : underlying (onFrames a) = LinearMap.range a.eval := by
  rw [← columns_span]
  change Submodule.span ℂ {z | ∃ i, (true : sphere 0) ≠ (sphere 0).point ∧
    true = true ∧ columns a i = z} = _
  have h : (true : sphere 0) ≠ (sphere 0).point := by change (true : Bool) ≠ false; decide
  congr 1
  ext z
  exact ⟨fun ⟨i,_,_,he⟩ => ⟨i,he⟩,fun ⟨i,he⟩ => ⟨i,h,rfl,he⟩⟩

def onPlanes (w : Plane ℂ r ↑N) : M := onFrames w.represented.choose

theorem onPlanes_space (w : Plane ℂ r ↑N) : underlying (onPlanes w) = w.space :=
  (onFrames_space _).trans w.represented.choose_spec

theorem onPlanes_cont : Continuous (onPlanes (r := r) (N := N)) := by
  apply continuous_coinduced_dom.mpr
  apply (onFrames_cont (r := r) (N := N)).congr
  intro a
  apply underlying_injective
  exact (onFrames_space a).trans (onPlanes_space (spanMap a)).symm

variable {X : Type} [TopologicalSpace X]
theorem all_planes : AllPlanes X := by
  intro E n j
  choose g hg using fun r => (@Grassmann.images (Level E.rank r) _ n).1 ℂ _ (j.level r)
  let b (r : ℕ) (x : Level E.rank r) := onPlanes (g r x)
  let F (x : X) := b (E.rank x) ⟨x,rfl⟩
  have hc : Continuous F := by
    apply BundleGroup.discreteLocal E.rank
    intro r
    have e (x : Level E.rank r) : F x.val = b r x := by
      obtain ⟨x,h⟩ := x
      subst r
      rfl
    simp_rw [e]
    exact onPlanes_cont.comp (g r).continuous
  refine ⟨⟨F,hc⟩,fun x => ?_⟩
  let y : Level E.rank (E.rank x) := ⟨x,rfl⟩
  exact congrArg SetLike.coe ((onPlanes_space (g _ y)).trans (Grassmann.imageRange _ (hg _) y))


lemma homotopic_single {E : PlaneBundle ℂ X} {j k : Emb E N} {g b : C(X,M)}
    (hg : Single j g) (hb : Single k b) : g.Homotopic b := by
  have piece (n : ℕ) : ∃ H : C(I × Level E.rank n,M),
      (∀ x, H (0,x) = g x.val) ∧ ∀ x, H (1,x) = b x.val := by
    obtain ⟨p,hp⟩ := (@Grassmann.images (Level E.rank n) _ N).1 ℂ _ (j.level n)
    obtain ⟨q,hq⟩ := (@Grassmann.images (Level E.rank n) _ N).1 ℂ _ (k.level n)
    obtain ⟨P,Q,hP,hQ,⟨H⟩⟩ := (@Grassmann.independence (Level E.rank n) _ N).1 ℂ _
      (j.level n) (k.level n) p q hp hq
    refine ⟨⟨_,onPlanes_cont.comp H.continuous⟩,?_,?_⟩
    · rintro ⟨x,hx⟩
      subst n
      apply underlying_injective
      change underlying (onPlanes (H _)) = _
      rw [onPlanes_space,H.apply_zero,hP]
      exact (Grassmann.imageRange _ hp ⟨x,rfl⟩).trans (SetLike.coe_injective (hg x).symm)
    · rintro ⟨x,hx⟩
      subst n
      apply underlying_injective
      change underlying (onPlanes (H _)) = _
      rw [onPlanes_space,H.apply_one,hQ]
      exact (Grassmann.imageRange _ hq ⟨x,rfl⟩).trans (SetLike.coe_injective (hb x).symm)
  choose H h₀ h₁ using piece
  let R := E.rank.comp (ContinuousMap.snd : C(I × X,X))
  let l (z : I × X) := H (E.rank z.2) (z.1,⟨z.2,rfl⟩)
  have hc : Continuous l := by
    apply BundleGroup.discreteLocal R
    intro n
    have eq (z : Level R n) : l z.val = H n (z.val.1,⟨z.val.2,z.property⟩) := by
      obtain ⟨z,hz⟩ := z
      subst n
      rfl
    simp_rw [eq]
    exact (H n).continuous.comp (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _))
  exact ⟨⟨⟨l,hc⟩,fun x => h₀ _ ⟨x,rfl⟩,fun x => h₁ _ ⟨x,rfl⟩⟩⟩

lemma widen_single {E : PlaneBundle ℂ X} {j : Emb E N} {g : C(X,M)}
    (hg : Single j g) (hn : N ≤ r) : Single (j.widenTo hn) g :=
  fun x => (hg x).trans (congrArg Set.range (funext fun v => (widen_pad hn (j.i x v)).symm))

lemma displays_iso (E F : PlaneBundle ℂ X) (g b : C(X,M))
    (hg : DisplaysPlane E g) (hb : DisplaysPlane F b) (e : E.Iso F) : g.Homotopic b := by
  obtain ⟨n,j,hj⟩ := hg
  obtain ⟨p,k,hk⟩ := hb
  have h : Single (k.pre e) b := by
    intro x
    refine (hk x).trans ?_
    let u := Transport.fiberIso e x
    exact (Set.range_comp (f := u) (g := fun z => GrassSpec.pad (k.i x z)) |>.trans
      (by rw [u.surjective.range_eq,Set.image_univ])).symm
  exact homotopic_single (widen_single hj (le_max_left n p)) (widen_single h (le_max_right n p))


lemma dot_sum_left (u : Fin r → PowerSpec.Vec) (v : PowerSpec.Vec) (x : CV r) :
    dot N (Fintype.linearCombination ℂ u x) v =
      ∑ i, conj (x i) * dot N (u i) v := by
  simp only [Fintype.linearCombination_apply,dot,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma dot_sum_right (u : Fin r → PowerSpec.Vec) (v : PowerSpec.Vec) (x : CV r) :
    dot N v (Fintype.linearCombination ℂ u x) = ∑ i, x i * dot N v (u i) := by
  simp only [Fintype.linearCombination_apply,dot,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable {k : ℕ}
def select (a : PowerSpec.Frame k N) (s : Fin r ↪ Fin k) : Stiefel ℂ r ↑N where
  eval := Fintype.linearCombination ℂ (a.vec ∘ s)
  inj := by
    intro x y he
    funext i
    have hh (z : CV r) : dot N (a.vec (s i)) (Fintype.linearCombination ℂ (a.vec ∘ s) z) =
        z i := by
      rw [dot_sum_right]
      simp [dot,Function.comp_apply,a.orth]
    exact (hh x).symm.trans ((congrArg (dot N (a.vec (s i))) he).trans (hh y))
  orth := by
    refine ⟨N,le_rfl,?_,?_⟩
    · intro z j hj
      simp [Fintype.linearCombination_apply,Finset.sum_apply,a.bound _ _ hj]
    · intro x y
      rw [← dot_pairing,dot_sum_left]
      apply Finset.sum_congr rfl
      intro i _
      rw [dot_sum_right]
      simp [dot,a.orth]

theorem selected_cont (s : Fin r ↪ Fin k) :
    Continuous (fun a : PowerSpec.Stage (sphere 0) k N => select a.frame s) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have eq (a : PowerSpec.Stage (sphere 0) k N) : columns (select a.frame s) i = a.frame.vec (s i) := by
    simp [columns,select,Fintype.linearCombination_apply_single]
  exact (PowerAssembly.frame_vec_cont (s i)).congr fun a => (eq a).symm

def active (b : Fin k → Bool) := {i // b i = true}
instance (b : Fin k → Bool) : Fintype (active b) := by unfold active; infer_instance
def slots (b : Fin k → Bool) : Fin (Fintype.card (active b)) ↪ Fin k :=
  (Fintype.equivFin (active b)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem selected_space (b : Fin k → Bool) (a : PowerSpec.Stage (sphere 0) k N)
    (ha : a.label = b) :
    (spanMap (select a.frame (slots b))).space =
      underlying (PowerSpec.proj _ ⟨k,N,a⟩) := by
  change LinearMap.range (Fintype.linearCombination ℂ (a.frame.vec ∘ slots b)) =
    PowerSpec.fiber (X := sphere 0) ⟨k,N,a⟩ true
  rw [Fintype.range_linearCombination]
  unfold PowerSpec.fiber
  congr 1
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨slots b i,by change (true : Bool) ≠ false; decide,
      by change a.label _ = _; rw [ha]; exact ((Fintype.equivFin (active b)).symm i).property,rfl⟩
  · rintro ⟨i,_,hi,rfl⟩
    let j : active b := ⟨i,by rw [← ha]; exact hi⟩
    refine ⟨Fintype.equivFin _ j,?_⟩
    exact congrArg (fun z : active b => a.frame.vec z.val)
      ((Fintype.equivFin _).symm_apply_apply j)

abbrev Gr := Σ n, Plane ℂ n ⊤

lemma gr_ext {p q : Gr} (h : p.2.space = q.2.space) : p = q := by
  have dim (u : Gr) : Module.finrank ℂ u.2.space = u.1 := by
    obtain ⟨a,he⟩ := u.2.represented
    rw [← he,LinearMap.finrank_range_of_inj a.inj]
    simp [Std]
  have he := (dim p).symm.trans ((congrArg (fun S : Submodule ℂ PowerSpec.Vec =>
    Module.finrank ℂ S) h).trans (dim q))
  obtain ⟨i,⟨A,ha⟩⟩ := p
  obtain ⟨j,⟨B,hb⟩⟩ := q
  change i = j at he
  change A = B at h
  subst i B
  rfl

theorem gr_exists (c : M) : ∃ p : Gr, p.2.space = underlying c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    obtain ⟨k,N,u⟩ := a
    exact ⟨⟨_,extendPlane le_top (spanMap (select u.frame (slots u.label)))⟩,
      selected_space u.label u rfl⟩

def gr (c : M) : Gr := (gr_exists c).choose
theorem gr_space (c : M) : (gr c).2.space = underlying c := (gr_exists c).choose_spec

theorem gr_cont : Continuous gr := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@PowerSpec.fiber (sphere 0)))).continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro k
  apply continuous_sigma_iff.mpr
  intro N
  let b : C(PowerSpec.Stage (sphere 0) k N,Fin k → Bool) := ⟨_,PowerAssembly.label_cont⟩
  apply BundleGroup.discreteLocal b
  intro t
  let l (a : Level b t) : Gr :=
    ⟨_,extendPlane le_top (spanMap (select a.val.frame (slots t)))⟩
  have hs : Continuous (spanMap : Stiefel ℂ (Fintype.card (active t)) ↑N → _) :=
    continuous_coinduced_rng
  have hl : Continuous l := continuous_sigmaMk.comp ((extendCont _ _).comp
    (hs.comp ((selected_cont _).comp continuous_subtype_val)))
  apply hl.congr
  intro a
  apply gr_ext
  exact (selected_space t a.val a.property).trans (gr_space _).symm


def stableMap (U : Tower) : C(M,Target U) := by
  let l : Gr → Target U := fun q => (q.1,U.inc q.1 q.2)
  have hl : Continuous l := continuous_sigma_iff.mpr fun n =>
    (continuous_const (y := (n : ℤ))).prodMk (U.emb n).continuous
  exact ⟨l ∘ gr,hl.comp gr_cont⟩

lemma stable_displays (U : Tower) {E : PlaneBundle ℂ X} {j : Emb E N}
    {g : C(X,M)} (hg : Single j g) : Displays U j 0 ((stableMap U).comp g) := by
  intro x
  let y : Level E.rank (E.rank x) := ⟨x,rfl⟩
  obtain ⟨p,hp⟩ := (@Grassmann.images _ _ N).1 ℂ _ (j.level (E.rank x))
  obtain ⟨v,_,hv⟩ := reindex U (E.dimension (E.rank x)) (extendPlane le_top (p y))
  have hv' : (v.space : Set PowerSpec.Vec) = Set.range (fun t => GrassSpec.pad (j.i x t)) :=
    congrArg SetLike.coe (hv.trans (Grassmann.imageRange _ hp y))
  have hh : gr (g x) = ⟨_,v⟩ :=
    gr_ext ((gr_space _).trans (SetLike.coe_injective ((hg x).trans hv'.symm)))
  have hmap : ((stableMap U).comp g) x = ((E.rank x : ℤ),U.inc _ v) := by
    change (((gr (g x)).1 : ℤ),U.inc _ (gr (g x)).2) = _
    rw [hh]
  rw [hmap]
  exact ⟨by simp,v,rfl,hv'⟩

lemma reflects [CompactSpace X] [T2Space X] (hc : FinCW X)
    (E F : PlaneBundle ℂ X) (g b : C(X,M)) (hg : DisplaysPlane E g) (hb : DisplaysPlane F b)
    (h : g.Homotopic b) : ofBundle E = ofBundle F := by
  obtain ⟨U,w,_,hU⟩ := StableGrass.representation.{0}
  obtain ⟨n,j,hj⟩ := hg
  obtain ⟨p,l,hl⟩ := hb
  have aux (B : PlaneBundle ℂ X) : ofBundle B = diff B 0 := by
    rw [diff,BundleGroup.completion.{0,0}.2.2.1,sub_zero]
  exact ((hU X hc).1.2.2.1 _ _ _ _
    ⟨E,0,aux E,n,j,_,stable_displays U hj,.refl _⟩
    ⟨F,0,aux F,p,l,_,stable_displays U hl,.refl _⟩).mpr
      ((ContinuousMap.Homotopic.refl (stableMap U)).comp h)

open JointTopology JointTopology.Bundles in
lemma plane_subbundle (r : C(X,ℕ)) (m : ℕ → ℕ) (w : ∀ n, C(Level r n,Plane ℂ n ↑(m n)))
    (h : ∀ x, m (r x) ≤ N) :
    Projection.Subbundle (VBundle.trivial ℂ X N)
      (fun x => (w (r x) ⟨x,rfl⟩).space.map (cut N)) := by
  classical
  intro x
  let A := Level r (r x)
  have ho : IsOpen {y | r y = r x} := (isOpen_discrete ({r x} : Set ℕ)).preimage r.continuous
  by_cases hx : r x = 0
  · refine ⟨_,0,fun i => Fin.elim0 i,ho,rfl,fun i => Fin.elim0 i,?_⟩
    intro y hy
    have hz : r y = 0 := (show r y = r x from hy).trans hx
    have he := Submodule.finrank_eq_zero.mp ((cut_rank (h y) (w (r y) ⟨y,rfl⟩)).trans hz)
    exact ⟨linearIndependent_empty_type, by rw [Set.range_eq_empty,Submodule.span_empty]; exact he.symm⟩
  let b : C(A,ℕ) := ⟨fun a => r a.val,r.continuous.comp continuous_subtype_val⟩
  let v (n : ℕ) : C(Level b n,Plane ℂ n ↑(m n)) :=
    (w n).comp ⟨fun z => ⟨z.val.val,z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have pos (y : A) : 1 ≤ b y := by
    change 1 ≤ r y.val
    rw [y.property]
    omega
  obtain ⟨U,n,s,op,mem,cs,hs⟩ := subbundle b m v (fun y => h y.val) pos ⟨x,rfl⟩
  let j : A → X := Subtype.val
  have hj : IsOpenEmbedding j := ho.isOpenEmbedding_subtypeVal
  let t (i : Fin n) : X → CV N := Function.extend j (s i) (fun _ => 0)
  have ht (i y) : t i (j y) = s i y := hj.injective.extend_apply _ _ _
  refine ⟨j '' U,n,t,hj.isOpenMap _ op,⟨⟨x,rfl⟩,mem,rfl⟩,?_,?_⟩
  · intro i
    have cc : ContinuousOn (s i : A → CV N) U :=
      ((Bundle.Trivial.homeomorphProd A (CV N)).continuous.comp_continuousOn (cs i)).snd
    have ct : ContinuousOn (t i) (j '' U) := by
      apply hj.isInducing.continuousOn_image_iff.mpr
      exact cc.congr (fun y _ => ht i y)
    exact (Bundle.Trivial.homeomorphProd X (CV N)).symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk ct)
  · rintro _ ⟨y,hy,rfl⟩
    simp_rw [ht]
    exact hs y hy

open BundleGroup BundleGroup.KernelBundle Transport in
theorem recover [CompactSpace X] (g : C(X,M)) : ∃ E, DisplaysPlane E g := by
  obtain ⟨U,_,_,_⟩ := StableGrass.representation.{0}
  let r : C(X,ℕ) := ⟨fun x => (gr (g x)).1,((show Continuous (Sigma.fst : Gr → ℕ) from continuous_sigma_iff.mpr (fun _ => continuous_const))).comp (gr_cont.comp g.continuous)⟩
  obtain ⟨m,w,hw⟩ := stages (U := U) r ((stableMap U).comp g)
    (fun x => ⟨(gr (g x)).2,rfl⟩)
  obtain ⟨N,hN⟩ := (isCompact_range
    ((continuous_of_discreteTopology (f := m)).comp r.continuous)).finite_of_discrete.bddAbove
  have bound (x : X) : m (r x) ≤ N := hN (Set.mem_range_self x)
  let W (x : X) := w (r x) ⟨x,rfl⟩
  let S (x : X) := (W x).space.map (cut N)
  have aux (n : ℕ) (x : Level r n) : Nonempty (BundleGroup.Frame S x.val n) := by
    obtain ⟨x,hx⟩ := x
    subst n
    have a := frames S (plane_subbundle r m w bound) x
    rwa [show Module.finrank ℂ (S x) = r x from cut_rank (bound x) _] at a
  let A := fun n x => (aux n x).some
  let B := bundle S r A
  let j : Emb B N := ⟨inc S r A,
    fun x => Function.LeftInverse.injective ((A _ ⟨x,rfl⟩).left _ (A _ ⟨x,rfl⟩).mem),
    (incGood S r A _ (proj_cont B) _).mp (taut B)⟩
  refine ⟨B,N,j,fun x => ?_⟩
  have hwx : (gr (g x)).2 = extendPlane le_top (W x) :=
    (U.emb (r x)).injective (hw (r x) ⟨x,rfl⟩)
  have hs : underlying (g x) = (W x).space :=
    (gr_space _).symm.trans (congrArg Plane.space hwx)
  have hr : LinearMap.range (j.i x) = S x := (A _ ⟨x,rfl⟩).ran _ (A _ ⟨x,rfl⟩).mem
  have hk (z : PowerSpec.Vec) (hz : z ∈ (W x).space) : GrassSpec.pad (cut N z) = z :=
    cut_pad (bound x) (Schubert.finite_supported _ hz)
  change (underlying (g x) : Set PowerSpec.Vec) = Set.range (GrassSpec.pad ∘ j.i x)
  rw [hs,Set.range_comp]
  change _ = GrassSpec.pad '' (LinearMap.range (j.i x) : Set (CV N))
  rw [hr]
  ext z
  constructor
  · intro hz
    exact ⟨_,⟨z,hz,rfl⟩,hk _ hz⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [hk y hy]
    exact hy

theorem geometry [CompactSpace X] [T2Space X] (hx : FinCW X) : PlaneClassification X where
  exists_map E := by
    obtain ⟨n,⟨j⟩⟩ := has_embedding E
    obtain ⟨g,hg⟩ := all_planes E n j
    exact ⟨g,n,j,hg⟩
  exists_bundle := recover
  independent := displays_iso
  reflects := reflects hx
  block_sum _ _ := block_sum

theorem comparison : ∃ R, Comparison R :=
  comparison_of_planes fun _ _ _ _ hx => ⟨geometry hx,all_planes⟩

end Grassmannian

section Spheres
open JointTopology.Homotopy P202.Cellular Set
open P202Specs.Topology (CubeBoundary)

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}

set_option maxHeartbeats 350000 in
theorem vertex_of_cube (b : X) (q : C(Cube (n+1),X)) (hs : Function.Surjective q)
    (hb : ∀ w, q w = b ↔ w ∈ CubeBoundary (n+1))
    (hf : ∀ w v, q w = q v → w = v ∨ q w = b) : Vertex b := by
  classical
  obtain ⟨d,hd⟩ := HCubeSphere.disk (n+1)
  let f := q.comp (⟨d.symm,d.symm.continuous⟩ : C(Disk (n+1),Cube (n+1)))
  have sur : Function.Surjective f := hs.comp d.symm.surjective
  have bd (w : Disk (n+1)) : f w = b ↔ w.val ∈ P202.Cellular.Sphere (n+1) := by
    change q (d.symm w) = b ↔ _
    rw [hb,← hd,d.apply_symm_apply]
  let cs := C4_7.cells b f
  let vertexCell : Cell X 0 := C4_7.Index.pole
  let top : Cell X (n+1) := C4_7.Index.disk
  have hp : b ∈ openCell X 0 vertexCell := ⟨⟨0,by simp⟩,rfl⟩
  have nc (x : OpenDisk (n+1)) : f (interiorInclusion _ x) ≠ b :=
    fun e => (Metric.mem_ball.mp x.property).ne (Metric.mem_sphere.mp ((bd (interiorInclusion _ x)).mp e))
  have dis : Disjoint (openCell X 0 vertexCell) (openCell X (n+1) top) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,rfl⟩ ⟨w,hw⟩
    exact nc w hw
  have cover (x : X) : x ∈ openCell X 0 vertexCell ∨ x ∈ openCell X (n+1) top := by
    obtain ⟨w,rfl⟩ := sur x
    rcases (Metric.mem_closedBall.mp w.property).lt_or_eq with h|h
    · exact Or.inr ⟨⟨w.val,Metric.mem_ball.mpr h⟩,rfl⟩
    · rw [(bd w).mpr (Metric.mem_sphere.mpr h)]
      exact Or.inl hp
  have hq : IsQuotientMap f := .of_surjective_continuous sur f.continuous
  have emb : IsEmbedding (interiorMap X (n+1) top) := by
    let U := ({b} : Set X)ᶜ
    let g := U.restrictPreimage f
    have inj : Function.Injective g := by
      intro x y h
      have e : f x = f y := congrArg Subtype.val h
      exact Subtype.ext (d.symm.injective ((hf _ _ e).resolve_right x.property))
    have eg : IsHomeomorph g := isHomeomorph_iff_isQuotientMap_injective.mpr
      ⟨hq.restrictPreimage_isOpen isClosed_singleton.isOpen_compl,inj⟩
    have ei : IsEmbedding (interiorInclusion (n+1)) := IsEmbedding.subtypeVal.codRestrict _ _
    exact (IsEmbedding.subtypeVal (p := fun x => x ∈ U)).comp
      (eg.isEmbedding.comp (ei.codRestrict (f ⁻¹' U) nc))
  have two : Finite (Σ k,Cell X k) := by
    apply Finite.of_surjective (fun a : Bool =>
      if a then (⟨0,vertexCell⟩ : Σ k,Cell X k) else ⟨_,top⟩)
    rintro ⟨k,c⟩
    change C4_7.Index n k at c
    cases c
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  refine ⟨P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_,two,vertexCell,hp⟩
  · intro k c
    change C4_7.Index n k at c
    cases c
    · exact IsEmbedding.of_subsingleton _
    · exact emb
  · rintro ⟨k,c⟩ _ ⟨l,a⟩ _ h
    change C4_7.Index n k at c
    change C4_7.Index n l at a
    cases c <;> cases a
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  · apply eq_univ_of_forall
    intro x
    rcases cover x with hx|hx <;> exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,hx⟩⟩
  · intro k c y _
    change C4_7.Index n k at c
    cases c
    · have hh := Metric.mem_sphere.mp y.property
      rw [Subsingleton.elim y.val 0,dist_self] at hh
      exact (zero_ne_one hh).elim
    · change f (boundaryInclusion _ y) ∈ _
      rw [(bd (boundaryInclusion _ y)).mpr y.property]
      exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨Nat.zero_lt_succ _,mem_iUnion.mpr ⟨vertexCell,hp⟩⟩⟩
  · intro k c
    let := Fintype.ofFinite (Σ k,Cell X k)
    refine ⟨Finset.univ,fun x _ => ?_⟩
    rcases cover x with hx|hx
    · exact mem_iUnion.mpr ⟨⟨_,vertexCell⟩,mem_iUnion.mpr ⟨Finset.mem_univ _,hx⟩⟩
    · exact mem_iUnion.mpr ⟨⟨_,top⟩,mem_iUnion.mpr ⟨Finset.mem_univ _,hx⟩⟩
  · intro B
    exact ⟨fun h _ c => h.preimage (characteristic X _ c).continuous,
      fun h => hq.isClosed_preimage.mp (h _ top)⟩

def sphereTwo : C(Cube 2,S2) :=
  ⟨fun w => square (w 0) (w 1),
   square_continuous.comp (f := fun w : Cube 2 => (w 0,w 1))
     ((continuous_apply 0).prodMk (continuous_apply 1))⟩

lemma sphereTwo_surj : Function.Surjective sphereTwo := by
  intro z
  cases z using OnePoint.rec with
  | infty => exact ⟨fun _ => 0,square_boundary _ _ (Or.inl rfl)⟩
  | coe z =>
    have rad_time (r : ℝ) : rad (Assembly.timeOf r) = chartR r := by
      unfold rad Assembly.timeOf chartR
      dsimp
      ring
    exact ⟨![Assembly.timeOf z.re,Assembly.timeOf z.im],
      (square_finite _ _ _).mpr (Prod.ext (rad_time _) (rad_time _))⟩

lemma sphereTwo_fiber (w v : Cube 2) (h : sphereTwo w = sphereTwo v) :
    w = v ∨ sphereTwo w = ∞ := by
  cases hw : sphereTwo w using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z =>
    have he := ((square_finite (w 0) (w 1) z).mp hw).trans
      ((square_finite (v 0) (v 1) z).mp (h.symm.trans hw)).symm
    left
    funext i
    fin_cases i
    · exact rad_inj (congrArg Prod.fst he)
    · exact rad_inj (congrArg Prod.snd he)

lemma sphereTwo_boundary (w : Cube 2) : sphereTwo w = ∞ ↔ w ∈ CubeBoundary 2 := by
  constructor
  · intro he
    by_contra hn
    have hm (i : Fin 2) : rad (w i) ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hl := lt_of_le_of_ne (w i).property.1
        (fun h => hn ⟨i,Or.inl (Subtype.ext h.symm)⟩)
      have hr := lt_of_le_of_ne (w i).property.2
        (fun h => hn ⟨i,Or.inr (Subtype.ext h)⟩)
      unfold rad
      constructor <;> linarith
    change square (w 0) (w 1) = ∞ at he
    unfold square at he
    rw [label_finite _ (hm 0),label_finite _ (hm 1)] at he
    exact OnePoint.coe_ne_infty _ he
  · rintro ⟨i,hi⟩
    apply square_boundary
    fin_cases i
    · exact hi.imp_right Or.inl
    · exact Or.inr (Or.inr hi)

theorem sphereTwo_vertex : Vertex (∞ : S2) :=
  vertex_of_cube (n := 1) ∞ sphereTwo sphereTwo_surj sphereTwo_boundary sphereTwo_fiber

omit [T2Space X] in
lemma vertex_finite {x : X} (h : Vertex x) : FinCW X := by
  obtain ⟨c,hc,_⟩ := h
  exact ⟨c,hc⟩

theorem bott_representative {R : Test} (h : Comparison R) :
    ∃ g : C(S2,D), R S2 beta g ∧ g ∞ = D.point ∧
      ∃ (u : Sequential.stableGroup ku 2) (b : Rep 2),
        Lift Configuration.act Configuration.valid 2 b u ∧
        ∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hc⟩ := h
  have hh := (hc S2 (vertex_finite sphereTwo_vertex)).2.2
  obtain ⟨_,_,_,_,_,_,_,based⟩ := hh
  obtain ⟨g,hg,hp⟩ := (based ∞ sphereTwo_vertex).1 ⟨beta,beta_reduced⟩
  exact ⟨g,hg,hp,bott_lift (a := Configuration.act) (v := Configuration.valid) g hp⟩


open P202Specs.Topology (PointedMap)
open private pullCube pull_surjective pull_homotopy from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1

abbrev Red (x : X) := ↥(evaluation ℂ x).ker

variable {x : X} {R : Test} {q : C(Cube n,X)}
  (hq : IsQuotientMap q) (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n)
  (hf : ∀ w v, q w = q v → w = v ∨ q w = x)

/-- A sphere may have a disjoint basepoint in dimension zero. -/
structure CubeDescent (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n) : Prop where
  cover : ∀ y, y = x ∨ ∃ w, q w = y
  fiber : ∀ w v, q w = q v → w = v ∨ q w = x
  onto : Function.Surjective (pullCube hb : PointedMap X D x D.point → ↥(CubicalLoop n D))
  hom : ∀ g k : PointedMap X D x D.point,
    GenLoop.Homotopic (pullCube hb g) (pullCube hb k) ↔ g.map.HomotopicRel k.map {x}

include hq hf in
lemma descent : CubeDescent hb :=
  ⟨fun y => .inr (hq.surjective y),hf,pull_surjective hq hb hf,pull_homotopy hq hb hf⟩

inductive Points : ℕ → Type where
  | pt (b : Bool) : Points 0

@[instance_reducible] def twoCells : CellStructure Bool where
  Cell := Points
  characteristic
    | _, .pt b => .const _ b

lemma bool_vertex : Vertex false := by
  classical
  let cs := twoCells
  let v (b : Bool) : Cell Bool 0 := Points.pt b
  have mem (b) : b ∈ openCell Bool 0 (v b) := ⟨⟨0,by simp⟩,rfl⟩
  have two : Finite (Σ k, Cell Bool k) := by
    apply Finite.of_surjective (fun b : Bool => (⟨0,v b⟩ : Σ k, Cell Bool k))
    rintro ⟨k,c⟩
    change Points k at c
    cases c with
    | pt b => exact ⟨b,rfl⟩
  refine ⟨P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_,two,v false,mem false⟩
  · intro k c
    change Points k at c
    cases c
    exact IsEmbedding.of_subsingleton _
  · rintro ⟨k,c⟩ _ ⟨l,d⟩ _ h
    change Points k at c
    change Points l at d
    cases c with
    | pt a =>
      cases d with
      | pt b =>
        apply Set.disjoint_left.mpr
        rintro y ⟨w,rfl⟩ ⟨z,hz⟩
        change b = a at hz
        exact h (hz ▸ rfl)
  · exact eq_univ_of_forall fun b => mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨_,mem b⟩⟩
  · intro k c y _
    change Points k at c
    cases c
    have hh := Metric.mem_sphere.mp y.property
    rw [Subsingleton.elim y.val 0,dist_self] at hh
    exact (zero_ne_one hh).elim
  · intro k c
    let := Fintype.ofFinite (Σ k,Cell Bool k)
    exact ⟨Finset.univ,fun b _ => mem_iUnion.mpr ⟨⟨_,v b⟩,mem_iUnion.mpr ⟨Finset.mem_univ _,mem b⟩⟩⟩
  · intro B
    exact ⟨fun h _ c => h.preimage (characteristic Bool _ c).continuous,
      fun _ => isClosed_discrete _⟩

def sphereZero : C(Cube 0,Bool) := .const _ true

lemma zero_boundary (w) : sphereZero w = false ↔ w ∈ CubeBoundary 0 :=
  ⟨fun h => Bool.noConfusion h,fun ⟨i,_⟩ => Fin.elim0 i⟩

lemma zero_descent : CubeDescent zero_boundary := by
  let w : Cube 0 := Fin.elim0
  refine ⟨?_,fun u v _ => .inl (Subsingleton.elim _ _),?_,?_⟩
  · rintro (_|_)
    · exact .inl rfl
    · exact .inr ⟨w,rfl⟩
  · intro g
    let f : C(Bool,D) := ⟨fun b => if b then g w else D.point,continuous_of_discreteTopology⟩
    exact ⟨⟨f,rfl⟩,GenLoop.ext _ _ fun z => congrArg g.val (Subsingleton.elim w z)⟩
  intro g k
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨⟨⟨fun z => if z.2 then H (z.1,w) else D.point,?_⟩,?_,?_⟩,?_⟩⟩
    · apply continuous_prod_of_discrete_right.mpr
      rintro (_|_)
      · exact continuous_const
      · exact H.continuous.comp (continuous_id.prodMk continuous_const)
    · rintro (_|_)
      · exact g.point.symm
      · exact H.apply_zero w
    · rintro (_|_)
      · exact k.point.symm
      · exact H.apply_one w
    · rintro s b (rfl : b = false)
      exact g.point.symm
  · rintro ⟨H⟩
    exact ⟨⟨⟨⟨fun z => H (z.1,true),H.continuous.comp (continuous_fst.prodMk continuous_const)⟩,
      fun _ => H.apply_zero true,fun _ => H.apply_one true⟩,fun _ _ ⟨i,_⟩ => Fin.elim0 i⟩⟩

theorem cube_equiv [CompactSpace X] (hx : Vertex x) (hc : Comparison R)
    (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n) (hd : CubeDescent hb) :
    ∃ e : Red x ≃ Spaces.pi n D, ∀ a : Red x, ∀ g : PointedMap X D x D.point,
      R X a.val g.map → e a = Quotient.mk' (pullCube hb g) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,K⟩ := (H X (vertex_finite hx)).2.2
  obtain ⟨exist,ev,eq⟩ := K x hx
  have ex (a : Red x) : ∃ g : PointedMap X D x D.point, R X a.val g.map := by
    obtain ⟨g,hg,hp⟩ := exist a
    exact ⟨⟨g,hp⟩,hg⟩
  choose g hg using ex
  let F (a : Red x) : Spaces.pi n D := Quotient.mk' (pullCube hb (g a))
  have key (a b : Red x) (k : PointedMap X D x D.point) (hk : R X b.val k.map) :
      F a = Quotient.mk' (pullCube hb k) ↔ a = b := by
    refine Quotient.eq.trans ((hd.hom (g a) k).trans ?_)
    exact (eq _ _ _ _ (hg a) hk (g a).point k.point).symm.trans Subtype.val_inj
  have inj : Function.Injective F := fun a b he => (key a b (g b) (hg b)).mp he
  have sur : Function.Surjective F := by
    intro y
    induction y using Quotient.inductionOn with
    | _ z =>
      obtain ⟨k,rfl⟩ := hd.onto z
      obtain ⟨a,ha⟩ := (H X (vertex_finite hx)).2.2.2.1 k.map
      let b : Red x := ⟨a,ev _ _ ha k.point⟩
      exact ⟨b,(key b b k ha).mpr rfl⟩
  exact ⟨Equiv.ofBijective F ⟨inj,sur⟩,fun a k hk => (key a a k hk).mpr rfl⟩

theorem pi_equiv [CompactSpace X] (hx : Vertex x) (hc : Comparison R)
    (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n) (hd : CubeDescent hb) :
    ∃ e : Red x ≃ ↥(Sequential.stableGroup ku n),
      ∀ a : Red x, ∀ g : PointedMap X D x D.point, R X a.val g.map →
      Lift Configuration.act Configuration.valid n (uncurryCubicalLoop (pullCube hb g)) (e a) := by
  obtain ⟨u,hu⟩ := cube_equiv hx hc hb hd
  obtain ⟨v,av,hv⟩ := representative_equiv _ _ ku_positive n
  refine ⟨(u.trans (loopPiEquiv (level 1) n)).trans v,fun a g hg => ?_⟩
  have e := hu a g hg
  change Lift _ _ _ _ (v (loopPiEquiv (level 1) n (u a)))
  rw [e]
  exact hv _

lemma red_one [CompactSpace X] {q : C(Cube 1,X)} (hx : Vertex x)
    (hq : IsQuotientMap q) (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary 1)
    (hf : ∀ w v, q w = q v → w = v ∨ q w = x) : Subsingleton (Red x) := by
  obtain ⟨U,w,hU,h⟩ := StableGrass.representation.{0}
  let : SimplyConnectedSpace U.space := Grassmann.connected.{0}.2.2 U hU
  let c := (h X (vertex_finite hx)).1
  obtain ⟨exist,_,eq⟩ := (h X (vertex_finite hx)).2 x hx
  have rank (a : Red x) (f : C(X,Target U)) (ha : Represents U a.val f)
      (hp : f x = (0,U.inc _ w)) (y : X) : (f y).1 = 0 := by
    let l : C(Cube 1,ℤ) := ContinuousMap.fst.comp (f.comp q)
    obtain ⟨v,rfl⟩ := hq.surjective y
    obtain ⟨t,ht⟩ := hq.surjective x
    have hh : l v = l t := PreconnectedSpace.constant inferInstance l.continuous
    change (f (q v)).1 = (f (q t)).1 at hh
    rw [hh,ht,hp]
  constructor
  intro a b
  obtain ⟨f,pf,hf'⟩ := exist a
  obtain ⟨g,pg,hg'⟩ := exist b
  let l : PointedMap X U.space x (U.inc _ w) :=
    ⟨ContinuousMap.snd.comp f,congrArg Prod.snd pf⟩
  let r : PointedMap X U.space x (U.inc _ w) :=
    ⟨ContinuousMap.snd.comp g,congrArg Prod.snd pg⟩
  have : Subsingleton (HomotopyGroup.Pi 1 U.space (U.inc _ w)) :=
    HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
  have he : GenLoop.Homotopic (pullCube hb l) (pullCube hb r) :=
    Quotient.exact (Subsingleton.elim (α := HomotopyGroup.Pi 1 U.space (U.inc _ w)) _ _)
  obtain ⟨H⟩ := (pull_homotopy hq hb hf l r).mp he
  apply (eq a b f g pf pg hf' hg').mpr
  refine ⟨⟨⟨⟨fun z => ((f z.2).1,H z),(f.continuous.comp continuous_snd).fst.prodMk
    H.continuous⟩,fun y => Prod.ext rfl (H.apply_zero y),fun y =>
      Prod.ext ((rank a f hf' pf y).trans (rank b g hg' pg y).symm) (H.apply_one y)⟩,?_⟩⟩
  exact fun t y hy => Prod.ext rfl (H.eq_fst t hy)

theorem pi_one : Subsingleton (Sequential.stableGroup ku 1) := by
  obtain ⟨s,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented 0
  have hx := vertex_of_cube (n := 0) (s ∞) q hq.surjective hb hf
  obtain ⟨R,hR⟩ := comparison
  obtain ⟨e,_⟩ := pi_equiv hx hR hb (descent hq hb hf)
  let := red_one hx hq hb hf
  exact e.symm.injective.subsingleton

def asRep (g : PointedMap X D x D.point) : Rep n := uncurryCubicalLoop (pullCube hb g)

def appendMap (g k : PointedMap X D x D.point) : PointedMap X D x D.point where
  map := ⟨fun y => (asPath (g.map y)).trans (asPath (k.map y)),
    Path.continuous_trans.comp (g.map.continuous.prodMk k.map.continuous)⟩
  point := by
    apply loop_ext
    intro t
    change ((asPath (g.map x)).trans (asPath (k.map x))) t = _
    rw [g.point,k.point,Path.trans_apply]
    split <;> rfl

omit [T2Space X] in
lemma append_rep (g k : PointedMap X D x D.point) :
    asRep hb (appendMap g k) = GenLoop.transAt (Fin.last n) (asRep hb g) (asRep hb k) := by
  apply GenLoop.ext
  intro w
  change ((asPath (g.map (q (Fin.init w)))).trans (asPath (k.map (q (Fin.init w))))) (w (Fin.last n)) =
    if (w (Fin.last n) : ℝ) ≤ 1 / 2 then
      asRep hb g (Function.update w (Fin.last n) (Set.projIcc 0 1 zero_le_one (2 * w (Fin.last n))))
    else asRep hb k (Function.update w (Fin.last n) (Set.projIcc 0 1 zero_le_one (2 * w (Fin.last n) - 1)))
  have upd (a : PointedMap X D x D.point) (s : I) :
      asRep hb a (Function.update w (Fin.last n) s) =
        asPath (a.map (q (Fin.init w))) s := by
    change asPath (a.map (q (Fin.init (Function.update w (Fin.last n) s))))
      (Function.update w (Fin.last n) s (Fin.last n)) = _
    rw [Fin.init_update_last,Function.update_self]
  rw [Path.trans_apply]
  split
  next h =>
    rw [upd, Set.projIcc_of_mem _ (show 2 * (w (Fin.last n) : ℝ) ∈ I by
      constructor <;> linarith [(w (Fin.last n)).property.1])]
  next h =>
    rw [upd, Set.projIcc_of_mem _ (show 2 * (w (Fin.last n) : ℝ) - 1 ∈ I by
      constructor <;> linarith [(w (Fin.last n)).property.2])]

theorem pi_add_equiv [CompactSpace X] (hx : Vertex x) (hc : Comparison R)
    (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n) (hd : CubeDescent hb) :
    ∃ e : Red x ≃+ ↥(Sequential.stableGroup ku n),
      ∀ a : Red x, ∀ g : PointedMap X D x D.point, R X a.val g.map →
      Lift Configuration.act Configuration.valid n (asRep hb g) (e a) := by
  obtain ⟨e,he⟩ := pi_equiv hx hc hb hd
  obtain ⟨v,av,hv⟩ := representative_equiv _ _ ku_positive n
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := hc
  obtain ⟨_,_,_,_,_,add,_,based⟩ := (H X (vertex_finite hx)).2.2
  have showE (a : Red x) (g : PointedMap X D x D.point) (hg : R X a.val g.map) :
      e a = v (Quotient.mk' (asRep hb g)) :=
    (lift_unique Configuration.act Configuration.valid n _).unique (he a g hg) (hv _)
  have ex (a : Red x) : ∃ g : PointedMap X D x D.point, R X a.val g.map := by
    obtain ⟨g,hg,hp⟩ := (based x hx).1 a
    exact ⟨⟨g,hp⟩,hg⟩
  refine ⟨{ toEquiv := e, map_add' := ?_ },he⟩
  intro a b
  obtain ⟨g,hg⟩ := ex a
  obtain ⟨k,hk⟩ := ex b
  have h : R X (a+b).val (appendMap g k).map :=
    add _ _ _ _ hg hk _ (fun _ => rfl)
  change e (a+b) = e a + e b
  rw [showE a g hg,showE b k hk,showE _ _ h,append_rep]
  refine Eq.trans ?_ (add_comm _ _)
  refine Eq.trans ?_ (av (Quotient.mk' (asRep hb k)) (Quotient.mk' (asRep hb g)))
  exact congrArg v (HomotopyGroup.mul_spec (i := Fin.last n)
    (p := asRep hb k) (q := asRep hb g)).symm

open Products (pb pb_of pb_comp pb_id)

lemma pt_rank : rankAt ℂ () (Products.line Unit) = 1 := by
  change (1 : ℤ) - 0 = 1
  simp

lemma point_class (a : K0 Unit) : a = rankAt ℂ () a • Products.line Unit := by
  apply sub_eq_zero.mp
  rw [← pb_id (a - _)]
  apply BottProduct.constantZero ()
  rw [BundleK.evaluation_zero_iff,map_sub,map_zsmul,pt_rank,smul_eq_mul,mul_one,sub_self]

def betaHom : ℤ →+ Red (∞ : S2) where
  toFun z := z • (⟨beta,beta_reduced⟩ : Red (∞ : S2))
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

theorem beta_bijective : Function.Bijective betaHom := by
  obtain ⟨t,ht⟩ := Products.ring.{0}
  let p := (ContinuousMap.fst : C(Unit × S2,Unit))
  let r := (ContinuousMap.snd : C(Unit × S2,S2))
  obtain ⟨e,he,_,hb,_⟩ := BottProduct.dualNumbers t ht Unit (pb p) (pb r) (pb_of p) (pb_of r)
  have linear (z : ℤ) : e (0,z • Products.line Unit) = pb r (betaHom z).val := by
    change e (0,z • Products.line Unit) = pb r (z • beta)
    rw [← show z • ((0, Products.line Unit) : K0 Unit × K0 Unit) = (0,z • Products.line Unit)
      from Prod.ext (smul_zero z) rfl,map_zsmul,hb,map_zsmul]
  constructor
  · intro z w eq
    have h := congrArg (fun x : K0 Unit × K0 Unit => rankAt ℂ () x.2)
      (e.injective ((linear z).trans ((congrArg (fun a : Red (∞ : S2) => pb r a.val) eq).trans
        (linear w).symm)))
    simpa only [map_zsmul,pt_rank,smul_eq_mul,mul_one] using h
  intro a
  obtain ⟨⟨c,d⟩,hd⟩ := e.surjective (pb r a.val)
  let z := rankAt ℂ () d
  have heq : pb p c + pb r (betaHom z).val = pb r a.val := by
    have first : e (c,0) = pb p c := by rw [he,map_zero,map_zero,AddMonoidHom.zero_apply,add_zero]
    rw [← first,← linear,← map_add,← show d = z • Products.line Unit from point_class d]
    simpa using hd
  let i : C(Unit,Unit × S2) := ContinuousMap.const _ ((),∞)
  have zero (b : Red (∞ : S2)) : pb i (pb r b.val) = 0 := by
    rw [pb_comp]
    exact BottProduct.constantZero _ _ b.property
  have hc := congrArg (pb i) heq
  rw [map_add,zero,zero,add_zero,pb_comp] at hc
  have hc' : c = 0 := (pb_id c).symm.trans hc
  rw [hc',map_zero,zero_add] at heq
  let j : C(S2,Unit × S2) := ⟨fun s => ((),s),continuous_const.prodMk continuous_id⟩
  have hj := congrArg (pb j) heq
  rw [pb_comp,pb_comp] at hj
  exact ⟨z,Subtype.ext (((pb_id _).symm.trans hj).trans (pb_id _))⟩

theorem pi_two (hc : Comparison R) :
    ∃ c : ↥(Sequential.stableGroup ku 2) ≃+ ℤ,
    ∃ g : C(S2,D), R S2 beta g ∧ g ∞ = D.point ∧
      ∃ (u : Sequential.stableGroup ku 2) (b : Rep 2),
        Lift Configuration.act Configuration.valid 2 b u ∧ c u = 1 ∧
        ∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2) := by
  obtain ⟨e,he⟩ := pi_add_equiv sphereTwo_vertex hc sphereTwo_boundary
    (descent (.of_surjective_continuous sphereTwo_surj sphereTwo.continuous) sphereTwo_boundary sphereTwo_fiber)
  let d := (AddEquiv.ofBijective betaHom beta_bijective).trans e
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,based⟩ := (h S2 (vertex_finite sphereTwo_vertex)).2.2
  obtain ⟨g,hg,hp⟩ := (based ∞ sphereTwo_vertex).1 (betaHom 1)
  have eq : (betaHom 1).val = beta := one_smul ℤ beta
  refine ⟨d.symm,g,eq ▸ hg,hp,d 1,asRep sphereTwo_boundary ⟨g,hp⟩,
    he _ ⟨g,hp⟩ hg,d.symm_apply_apply _,?_⟩
  intro w
  rfl

open Products (space spaceModel)
open BottProductSpec (wedge)
open GluingSpec (collapse)

lemma collapse_faithful (P : ProductSpec.Pair.{0}) (u v : P.space)
    (h : collapse P.sub P.closed u = collapse P.sub P.closed v) (hu : u ∉ P.sub) :
    u = v := by
  classical
  let : TopologicalSpace (Option P.space) := ⊤
  let f : C(P.space,Option P.space) := ⟨fun z => if z ∈ P.sub then none else some z,
    continuous_top⟩
  obtain ⟨g,hg,_⟩ := (spaceModel P).lift f none (fun z hz => ite_eq_left hz)
  have eq := (hg u).symm.trans ((congrArg g h).trans (hg v))
  change (if u ∈ P.sub then none else some u) = (if v ∈ P.sub then none else some v) at eq
  split_ifs at eq
  simp_all

variable [CompactSpace X]
def smashParam (x : X) (q : C(Cube n,X)) : C(Cube (n+2),space (wedge x)) :=
  (collapse (wedge x).sub (wedge x).closed).comp
    ⟨fun w => (q (fun i => w (Fin.castAdd 2 i)),sphereTwo (fun i => w (Fin.natAdd n i))),
      by fun_prop⟩

theorem smash_sphere (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n) (hd : CubeDescent hb) :
    IsQuotientMap (smashParam x q) ∧
    (∀ w, smashParam x q w = (space (wedge x)).point ↔ w ∈ CubeBoundary (n+2)) ∧
    (∀ w v, smashParam x q w = smashParam x q v → w = v ∨
      smashParam x q w = (space (wedge x)).point) := by
  let P := wedge x
  let l (w : Cube (n+2)) : Cube n := fun i => w (Fin.castAdd 2 i)
  let r (w : Cube (n+2)) : Cube 2 := fun i => w (Fin.natAdd n i)
  let f (w : Cube (n+2)) := (q (l w), sphereTwo (r w))
  have mem (w) : f w ∈ P.sub ↔ w ∈ CubeBoundary (n+2) := by
    change q (l w) = x ∨ sphereTwo (r w) = ∞ ↔ _
    rw [hb,sphereTwo_boundary]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨Fin.castAdd 2 i,hi⟩
      · exact ⟨Fin.natAdd n i,hi⟩
    · rintro ⟨i,hi⟩
      refine Fin.addCases (motive := fun i => (w i = 0 ∨ w i = 1) → _) ?_ ?_ i hi
      · exact fun j h => .inl ⟨j,h⟩
      · exact fun j h => .inr ⟨j,h⟩
  have base : collapse P.sub P.closed (x,∞) = (space P).point :=
    (spaceModel P).base _ (Or.inl rfl)
  refine ⟨.of_surjective_continuous ?_ (smashParam x q).continuous,?_,?_⟩
  · intro y
    have sur : ∃ p, collapse P.sub P.closed p = y := by
      rcases (spaceModel P).onto y with h|h
      · exact ⟨_,base.trans h.symm⟩
      exact h
    obtain ⟨⟨a,b⟩,rfl⟩ := sur
    rcases hd.cover a with ha|⟨w,rfl⟩
    · let z : Cube (n+2) := fun _ => 0
      exact ⟨z,((spaceModel P).base (f z) ((mem z).mpr ⟨0,Or.inl rfl⟩)).trans
        ((spaceModel P).base (a,b) (Or.inl ha)).symm⟩
    obtain ⟨v,rfl⟩ := sphereTwo_surj b
    refine ⟨Fin.append w v,congrArg (collapse P.sub P.closed) ?_⟩
    change f (Fin.append w v) = _
    simp [f,l,r]
  · intro w
    rw [← mem]
    refine ⟨fun h => ?_,(spaceModel P).base _⟩
    by_contra hn
    have he := collapse_faithful P (f w) (x,∞) (h.trans base.symm) hn
    exact hn (he.symm ▸ (show (x,∞) ∈ P.sub from Or.inl rfl))
  · intro w v h
    by_cases hw : f w ∈ P.sub
    · exact .inr ((spaceModel P).base _ hw)
    have he := collapse_faithful P (f w) (f v) h hw
    have hl := (hd.fiber (l w) (l v) (congrArg Prod.fst he)).resolve_right (fun e => hw (.inl e))
    have hr := (sphereTwo_fiber (r w) (r v) (congrArg Prod.snd he)).resolve_right
      (fun e => hw (.inr e))
    exact .inl ((Fin.append_castAdd_natAdd (m := n) (n := 2) (f := w)).symm.trans
      ((congrArg₂ Fin.append hl hr).trans Fin.append_castAdd_natAdd))

theorem periodic (k : ℕ) : Nonempty (↥(Sequential.stableGroup ku (k+1 : ℕ)) ≃+
    ↥(Sequential.stableGroup ku (k+1+2 : ℕ))) := by
  obtain ⟨R,hR⟩ := comparison
  obtain ⟨s,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented k
  have hx := vertex_of_cube (n := k) (s ∞) q hq.surjective hb hf
  obtain ⟨e,_⟩ := pi_add_equiv hx hR hb (descent hq hb hf)
  obtain ⟨hq',hb',hf'⟩ := smash_sphere hb (descent hq hb hf)
  have hy := vertex_of_cube (n := k+2) _ _ hq'.surjective hb' hf'
  obtain ⟨d,_⟩ := pi_add_equiv hy hR hb' (descent hq' hb' hf')
  obtain ⟨t,ht⟩ := Products.ring.{0}
  obtain ⟨_,b,_⟩ := (BottProduct.bott t ht).1 _ (s ∞) (pb _) (pb _) (pb _)
    (pb_of _) (pb_of _) (pb_of _)
  exact ⟨(e.symm.trans b).trans d⟩

theorem pi_odd (k : ℕ) : Subsingleton (Sequential.stableGroup ku (2*k+1 : ℕ)) := by
  induction k with
  | zero => simpa using pi_one
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
    obtain ⟨e⟩ := periodic (2*k)
    exact e.symm.injective.subsingleton

theorem pi_even (k : ℕ) : Nonempty (↥(Sequential.stableGroup ku (2*k+2 : ℕ)) ≃+ ℤ) := by
  induction k with
  | zero =>
    obtain ⟨R,hR⟩ := comparison
    obtain ⟨e,_⟩ := pi_two hR
    exact ⟨e⟩
  | succ k ih =>
    rw [show 2*(k+1)+2 = 2*k+1+1+2 by omega]
    obtain ⟨e⟩ := periodic (2*k+1)
    exact ⟨e.symm.trans ih.some⟩

open KuStableProductSpec (Representatives Stages Formula Associative)
open KuStableProduct (cross cross_apply bd_snoc bd_split)

abbrev G (n : ℕ) := PiK Configuration.act Configuration.valid n
abbrev Pair : Mult Configuration.act Configuration.valid := Configuration.multiplication
abbrev MulFamily := KuStableProductSpec.Products Configuration.act Configuration.valid

theorem reps : Representatives Configuration.act Configuration.valid := by
  intro n
  obtain ⟨e,he,h⟩ := representative_equiv _ _ ku_positive n
  refine ⟨e,he,fun g z => ⟨fun hz => ?_,fun eq => eq ▸ h g⟩⟩
  exact (lift_unique _ _ n g).unique (h g) hz

theorem stages : Stages Configuration.act Configuration.valid := by
  intro n
  obtain ⟨e,he,h⟩ := stage_equiv _ _ ku_positive n
  refine ⟨e,he,fun g z => ⟨fun hz => ?_,fun eq => eq ▸ h g⟩⟩
  exact (stage_unique _ _ n g).unique (h g) hz

lemma class_eq {i : ℕ} {g : CubicalLoop (i+2) (level 2)} {k : Rep i} {y z : G i}
    (hg : Stage Configuration.act Configuration.valid i g y)
    (hk : Lift Configuration.act Configuration.valid i k z)
    (H : GenLoop.Homotopic g (raise Configuration.act Configuration.valid i k)) : y = z := by
  obtain ⟨e,_,h⟩ := stages i
  obtain ⟨b,hb,he⟩ := hk
  have eq : b = raise Configuration.act Configuration.valid i k := GenLoop.ext _ _ he
  subst b
  exact ((h _ _).mp hg).symm.trans ((congrArg e (Quotient.sound H)).trans ((h _ _).mp hb))

omit [T2Space X] [CompactSpace X] in
lemma asRep_snoc (g : PointedMap X D x D.point) (w : Cube n) (s : I) :
    asRep hb g (Fin.snoc w s) = asPath (g.map (q w)) s := by
  change asPath (g.map (q (Fin.init (Fin.snoc w s : Cube (n+1))))) ((Fin.snoc w s : Cube (n+1)) (Fin.last n)) = _
  rw [Fin.init_snoc,Fin.snoc_last]

/-- Use the two suspension coordinates in the order prescribed by the structure maps. -/
def pairCoords (q : C(Cube n,X)) : C(Cube (n+2+2),(X × S2) × I × I) :=
  ⟨fun w => ((q (fun i => w (Fin.castAdd 2 i).castSucc.castSucc),
    sphereTwo (fun i => w (Fin.natAdd n i).castSucc.castSucc)),
    w (Fin.last _),w (Fin.last _).castSucc),by fun_prop⟩

omit [T2Space X] [CompactSpace X] in
lemma coords_snoc (q : C(Cube n,X)) (w : Cube (n+2)) (s t : I) :
    pairCoords q (Fin.snoc (Fin.snoc w t) s) =
      ((q (fun i => w (Fin.castAdd 2 i)),sphereTwo (fun i => w (Fin.natAdd n i))), s,t) := by
  simp only [pairCoords,ContinuousMap.coe_mk,Fin.snoc_castSucc,Fin.snoc_last]

include hb in
lemma coords_boundary (w : Cube (n+2+2)) (hw : w ∈ KuStableProduct.bd _) :
    (pairCoords q w).1 ∈ (wedge x).sub ∨ (pairCoords q w).2.1 = 0 ∨
      (pairCoords q w).2.1 = 1 ∨ (pairCoords q w).2.2 = 0 ∨ (pairCoords q w).2.2 = 1 := by
  cases w using Fin.snocCases
  rename_i w s
  cases w using Fin.snocCases
  rename_i w t
  rw [bd_snoc,bd_snoc] at hw
  rw [coords_snoc]
  rcases hw with (h|h)|h
  · rcases bd_split (i := n) (j := 2) w h with a|a
    · exact .inl (Or.inl ((hb _).mpr a))
    · exact .inl (Or.inr ((sphereTwo_boundary _).mpr a))
  · exact .inr (.inr (.inr h))
  · exact .inr (h.imp_right Or.inl)

lemma pairs_on_cube (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n)
    (hb' : ∀ w, smashParam x q w = (space (wedge x)).point ↔ w ∈ CubeBoundary (n+2))
    (g : PointedMap X D x D.point) (k : PointedMap S2 D ∞ D.point)
    (l : C(X × S2,D)) (d : PointedMap (space (wedge x)) D (space (wedge x)).point D.point)
    (hd : ∀ z, d.map (collapse (wedge x).sub (wedge x).closed z) = l z)
    (hp : Pairs Configuration.act Configuration.valid Pair g.map k.map l (wedge x).sub) :
    GenLoop.Homotopic (cross Pair (asRep hb g) (asRep sphereTwo_boundary k))
      (raise Configuration.act Configuration.valid (n+2) (asRep hb' d)) := by
  obtain ⟨p,r,hp,hr,⟨H⟩⟩ := hp
  let f := pairCoords q
  have start (w : Cube (n+2+2)) :
      p (f w) = cross Pair (asRep hb g) (asRep sphereTwo_boundary k) w := by
    cases w using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    unfold f
    erw [coords_snoc,hp,cross_apply,asRep_snoc,asRep_snoc]
  have finish (w : Cube (n+2+2)) :
      r (f w) = raise Configuration.act Configuration.valid (n+2) (asRep hb' d) w := by
    cases w using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    rename_i w t
    unfold f
    rw [coords_snoc,hr]
    let v : Cube (n+2+1) := Fin.snoc w t
    change _ = Configuration.act (circle 1 ((Fin.snoc v s : Cube (n+2+2)) (Fin.last _)))
      (asRep hb' d (Fin.init (Fin.snoc v s : Cube (n+2+2))))
    rw [Fin.snoc_last,Fin.init_snoc]
    unfold v
    rw [asRep_snoc]
    exact congrArg (fun y : D => Configuration.act (circle 1 s) (asPath y t)) (hd _).symm
  exact ⟨⟨⟨⟨fun z => H (z.1,f z.2),
    H.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩,
    fun w => (H.apply_zero _).trans (start w),fun w => (H.apply_one _).trans (finish w)⟩,
    fun t w hw => (H.eq_fst t (coords_boundary hb w hw)).trans (start w)⟩⟩


variable {t : Products.Binary.{0}} {μ : MulFamily}
  {k : PointedMap S2 D ∞ D.point} {u : G 2}

lemma bott_iso_at (hc : Comparison R) (ht : Products.TensorRing t)
    (hext : External Configuration.act Configuration.valid Pair R t)
    (hμ : Formula Configuration.act Configuration.valid Pair μ)
    (hk : R S2 beta k.map) (hu : Lift Configuration.act Configuration.valid 2
      (asRep sphereTwo_boundary k) u) (hx : Vertex x)
    (hb : ∀ w, q w = x ↔ w ∈ CubeBoundary n) (hd : CubeDescent hb) :
    Function.Bijective (fun z : G n => μ n 2 z u) := by
  obtain ⟨e,he⟩ := pi_add_equiv hx hc hb hd
  obtain ⟨hq',hb',hf'⟩ := smash_sphere hb hd
  have hy := vertex_of_cube (n := n+1) _ _ hq'.surjective hb' hf'
  obtain ⟨d,hd'⟩ := pi_add_equiv hy hc hb' (descent hq' hb' hf')
  let P := wedge x
  let p := (ContinuousMap.fst : C(X × S2,X))
  let r := (ContinuousMap.snd : C(X × S2,S2))
  let c := collapse P.sub P.closed
  obtain ⟨inj,b,hbott⟩ := (BottProduct.bott t ht).1 X x (pb p) (pb r) (pb c)
    (pb_of p) (pb_of r) (pb_of c)
  suffices h : (fun z : G n => μ n 2 z u) = ⇑((e.symm.trans b).trans d) by
    rw [h]
    exact AddEquiv.bijective _
  funext z
  obtain ⟨a,rfl⟩ := e.surjective z
  change μ n 2 (e a) u = d (b (e.symm (e a)))
  rw [e.symm_apply_apply]
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := hc
  have fx := vertex_finite hx
  have fs := vertex_finite sphereTwo_vertex
  have fp := KuTensor.finite_prod fx fs
  obtain ⟨_,_,_,_,_,_,_,based⟩ := (H X fx).2.2
  obtain ⟨g,hg,hgx⟩ := (based x hx).1 a
  obtain ⟨l,hl,hlw,hpair⟩ := (hext X S2 fx fs (pb p) (pb r) (pb_of p) (pb_of r)
    a.val beta g k.map hg hk).2 x ∞ hx sphereTwo_vertex hgx k.point
  obtain ⟨m,hm,hm₀⟩ := (spaceModel P).lift l D.point hlw
  obtain ⟨_,existsM,_,_,_,_,pull,base⟩ := (H (space P) (vertex_finite hy)).2.2
  obtain ⟨v,hv⟩ := existsM m
  let w : Red (space P).point := ⟨v,(base _ hy).2.1 v m hv hm₀⟩
  have eq : w = b a := by
    apply inj
    change pb c v = pb c (b a).val
    refine Eq.trans ?_ (hbott a).symm
    have h1 := pull _ fp c (pb c) (pb_of c) v m hv
    have h2 : m.comp c = l := ContinuousMap.ext hm
    have h3 : R (X × S2) (pb c v) l := (congrArg (R (X × S2) (pb c v)) h2).mp h1
    exact ((H _ fp).2.2.2.2.1 _ _ _ _ h3 hl).mpr (.refl _)
  rw [← eq]
  let g' : PointedMap X D x D.point := ⟨g,hgx⟩
  let m' : PointedMap (space P) D (space P).point D.point := ⟨m,hm₀⟩
  exact class_eq (KuStableProduct.stage_cross Pair hμ (he a g' hg) hu) (hd' w m' hv)
    (pairs_on_cube hb hb' g' k l m' hm hpair)

theorem bott_iso (hc : Comparison R) (ht : Products.TensorRing t)
    (hext : External Configuration.act Configuration.valid Pair R t)
    (hμ : Formula Configuration.act Configuration.valid Pair μ)
    (hk : R S2 beta k.map) (hu : Lift Configuration.act Configuration.valid 2
      (asRep sphereTwo_boundary k) u) (j : ℕ) :
    Function.Bijective (fun z : G j => μ j 2 z u) := by
  cases j with
  | zero => exact bott_iso_at hc ht hext hμ hk hu bool_vertex zero_boundary zero_descent
  | succ j =>
    obtain ⟨s,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented j
    have hx := vertex_of_cube (n := j) (s ∞) q hq.surjective hb hf
    exact bott_iso_at hc ht hext hμ hk hu hx hb (descent hq hb hf)

section Coefficients

variable (E : ∀ i : ℕ, G i ≃+ G (i+2)) (ρ : G 2 ≃+ ℤ)

/-- Normalize in degree two, and transport the coordinates by actual multiplication by u. -/
def coefficient : ∀ i, G i →+ ℤ
  | 0 => ρ.toAddMonoidHom.comp (E 0).toAddMonoidHom
  | 1 => 0
  | i+2 => (coefficient i).comp (E i).symm.toAddMonoidHom

lemma coeff_step (i) (x : G i) : coefficient E ρ (i+2) (E i x) = coefficient E ρ i x := by
  change coefficient E ρ i ((E i).symm (E i x)) = _
  rw [AddEquiv.symm_apply_apply]

lemma coeff_two (x : G 2) : coefficient E ρ 2 x = ρ x := by
  change ρ (E 0 ((E 0).symm x)) = _
  rw [AddEquiv.apply_symm_apply]

lemma coeff_range (j : ℕ) : Function.Injective (coefficient E ρ j) ∧
    ∀ z, z ∈ Set.range (coefficient E ρ j) ↔ Even j ∨ z = 0 := by
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨ρ.injective.comp (E 0).injective,fun z => ⟨fun _ => Or.inl ⟨0,rfl⟩,fun _ => ?_⟩⟩
    exact ((ρ.surjective).comp (E 0).surjective) z
  | one =>
    let : Subsingleton (G 1) := pi_one
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ?_⟩
    constructor
    · rintro ⟨y,rfl⟩
      exact .inr rfl
    · rintro (e|rfl)
      · exact ((by decide : ¬ Even (1 : ℕ)) e).elim
      exact ⟨0,rfl⟩
  | more i ih _ =>
    refine ⟨ih.1.comp (E i).symm.injective,fun z => ?_⟩
    have ev : Even (i+2) ↔ Even i := by simp [Nat.even_add]
    rw [ev,← ih.2 z]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨(E i).symm y,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨E i x,coeff_step _ _ _ _⟩

lemma assoc_two (ha : Associative Configuration.act Configuration.valid μ)
    (i j : ℕ) (x : G i) (y : G j) (z : G 2) :
    μ (i+j) 2 (μ i j x y) z = μ i (j+2) x (μ j 2 y z) :=
  ha i j 2 x y z

lemma coeff_product (ha : Associative Configuration.act Configuration.valid μ)
    (norm : ρ u = 1) (step : ∀ i (z : G i), E i z = μ i 2 z u)
    (i j : ℕ) (x : G i) (y : G j) :
    coefficient E ρ (i+j) (μ i j x y) = coefficient E ρ i x * coefficient E ρ j y := by
  induction j using Nat.twoStepInduction with
  | zero =>
    let e := (E 0).symm u
    have eu : μ 0 2 e u = u := (step 0 e).symm.trans ((E 0).apply_symm_apply u)
    have right : μ i 0 x e = x := by
      apply (E i).injective
      rw [step,step]
      exact (assoc_two ha i 0 x e u).trans (congrArg (μ i 2 x) eu)
    have ce : coefficient E ρ 0 e = 1 :=
      (congrArg ρ ((E 0).apply_symm_apply u)).trans norm
    have ey : y = coefficient E ρ 0 y • e := by
      apply (coeff_range E ρ 0).1
      rw [map_zsmul,ce,smul_eq_mul,mul_one]
    have prod : μ i 0 x y = coefficient E ρ 0 y • x :=
      (congrArg (μ i 0 x) ey).trans ((map_zsmul _ _ _).trans
        (congrArg (coefficient E ρ 0 y • ·) right))
    rw [prod,map_zsmul,smul_eq_mul,mul_comm]
    rfl
  | one =>
    let : Subsingleton (G 1) := pi_one
    rw [Subsingleton.elim y 0,map_zero,map_zero,map_zero,mul_zero]
  | more j ih _ =>
    obtain ⟨b,rfl⟩ := (E j).surjective y
    have h : μ i (j+2) x (E j b) = E (i+j) (μ i j x b) := by
      rw [step,step]
      exact (assoc_two ha i j x b u).symm
    rw [h]
    change coefficient E ρ (i+j+2) _ = _
    rw [coeff_step,coeff_step,ih]

end Coefficients

theorem polynomial (hc : Comparison R) (ht : Products.TensorRing t)
    (hext : External Configuration.act Configuration.valid Pair R t) :
    Polynomial Configuration.act Configuration.valid Pair R := by
  obtain ⟨μ,hμ,ha⟩ := KuStableProduct.laws Configuration.act Configuration.valid Pair
    (fun _ _ => Configuration.act_formula) (fun _ _ => Configuration.mul_formula)
    ku_positive reps stages
  obtain ⟨ρ,g,hg,hg₀,u,b,hb,hn,form⟩ := pi_two hc
  let k : PointedMap S2 D ∞ D.point := ⟨g,hg₀⟩
  have eq : b = asRep sphereTwo_boundary k := GenLoop.ext _ _ form
  subst b
  have bij := bott_iso (k := k) hc ht hext hμ hg hb
  let E (i : ℕ) : G i ≃+ G (i+2) := AddEquiv.ofBijective ((μ i 2).flip u) (bij i)
  refine ⟨Assembly.ku_connective,coefficient E ρ,coeff_range E ρ,ku_lift,
    lift_unique _ _,⟨g,hg,hg₀,u,_,hb,(coeff_two E ρ u).trans hn,form⟩,?_⟩
  intro i j f k' x y hx hy
  obtain ⟨b,hb,hf⟩ := hμ i j f k' x y hx hy
  exact ⟨b,μ i j x y,hb,coeff_product E ρ ha hn (fun _ _ => rfl) i j x y,hf⟩

theorem result : ConnectiveSpec.result := by
  obtain ⟨R,hR⟩ := comparison
  obtain ⟨t,ht⟩ := Products.ring.{0}
  have hm : AssemblySpec.Models Configuration.act := fun _ _ => Configuration.act_formula
  have hp : ∀ i j x y, atLabel (Pair.pair i j x y) = productAt x y :=
    fun _ _ => Configuration.mul_formula
  have h := KuRelativeTensor.external Configuration.act Configuration.valid Pair hm hp
    ku_positive R t hR ht
  exact ⟨Configuration.act,Configuration.valid,Pair,hm,hp,ku_positive,R,t,ht,hR,h,polynomial hR ht h⟩
end Spheres
end IndexGeometry.TOP05.ConnectiveK
