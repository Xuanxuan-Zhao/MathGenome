import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.UniformMapping
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftHorizontalExpansion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftProductTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftLocalizationTools

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.Results.Horizontal
open Psi LiftApproximation LiftBundleGeometry Active BundleCalculus ProductTransport
variable (d : BundleData) (g : ProductFrames d)
open ClosedDuality
set_option maxHeartbeats 800000
/-- A section tests the action. A covector and a fiber vector test the symbol. -/
abbrev Probe (m : d.M) := d.D.total.sections ⊕ (Cotangent d.M m × d.D.total.fiber m)
abbrev FieldAt (a : Fin d.P.n) :=
  ∀ x : d.X, x ∈ d.P.U a → ∀ y : d.F, Probe d (d.Z.enter a (x,y)) →
    d.H.total.fiber (d.Z.enter a (x,y))

def run (t : Term d.D.total d.H.total) (m : d.M) : Probe d m → d.H.total.fiber m
  | .inl s => value t s m
  | .inr (ξ,v) => t.change.sym t.limit m ξ v

/-- One finite family must pass both tests. Outside the principal chart its sum vanishes. -/
def Built (a : Fin d.P.n) (rapid : Prop) (f : FieldAt d a) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → Term d.D.total d.H.total),
    (rapid → ∀ j, JointExpansions.AN19.Smoothing univ (t j).piece.a) ∧
    (∀ m ∉ d.Z.region a, ∀ p, (∑ j, run d (t j) m p) = 0) ∧
    ∀ x hx y p, (∑ j, run d (t j) _ p) = f x hx y p

variable {d} {a : Fin d.P.n} {rapid : Prop}

theorem built_sum {ι : Type} [Fintype ι] (f : ι → FieldAt d a)
    (h : ∀ i, Built d a rapid (f i)) {u : FieldAt d a}
    (hu : ∀ x hx y p, (∑ i, f i x hx y p) = u x hx y p) :
    Built d a rapid u := by
  choose J I t hr ho hi using h
  refine ⟨Σ i, J i,inferInstance,fun j => t j.1 j.2,fun r j => hr _ r _,?_,?_⟩
  · intro m hm p
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun i _ => ho i m hm p
  intro x hx y p
  rw [Fintype.sum_sigma,← hu]
  exact Finset.sum_congr rfl fun i _ => hi i x hx y p

theorem built_zero {u : FieldAt d a} (h : ∀ x hx y p, u x hx y p = 0) :
    Built d a rapid u := by
  refine ⟨Empty,inferInstance,Empty.elim,fun _ i => i.elim,?_,?_⟩
  · intros; simp
  intros; simp [h]

variable (d) (a : Fin d.P.n)

def inputCol (s : d.D.total.sections) (y b : d.F) (l : Fin d.V.rank) :=
  (horizontal_input d s a y b l).choose

def target (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E') : FieldAt d a :=
  fun x hx y p => (columns d.H a x hx y y).symm fun l =>
    match p with
    | .inl s => (d.P.φ a x : ℂ) • (A (inputCol d a s y y l)).val x
    | .inr (ξ,v) => ((d.P.φ a x : ℂ)^2) • zeroAxis σ x (HorizontalCov d.Z a x y ξ)
        (d.D.col a x hx y y v l)

/-- Identify the pointwise formula in the passive frame centered at y. Assembly
then gives a smooth section on the entire manifold for this single patch. -/
theorem finish_patch (slices : LiftApproximation.Spec.slices)
    (partialActions : LiftApproximation.Spec.partialActions)
    (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E')
    (h : Built d a rapid (target d a A σ))
    (u : Psi.Symbol d.D.total d.H.total)
    (ho : ∀ m ∉ d.Z.region a, ∀ ξ, u m ξ = 0)
    (hi : ∀ x (hx : x ∈ d.P.U a) y l ξ v,
      d.H.col a x hx y y (u _ ξ v) l =
        ((d.P.φ a x : ℂ)^2) • zeroAxis σ x (HorizontalCov d.Z a x y ξ)
          (d.D.col a x hx y y v l)) :
    ∃ H : Action d.D.total d.H.total, LocalExpansion H u rapid ∧
      ∀ s, HorizontalFormula d A s (H s) a := by
  obtain ⟨ι,I,t,hr,hout,hin⟩ := h
  choose F hF hG using fun s => horizontal_output d A s a
  have hv (s : d.D.total.sections) (m : d.M) : F s m = ∑ j, value (t j) s m := by
    by_cases hm : m ∈ d.Z.region a
    · obtain ⟨x,hx,y,rfl⟩ : ∃ x ∈ d.P.U a, ∃ y, d.Z.enter a (x,y) = m :=
        ⟨_,hm,_,LiftBundleGeometry.Results.enter_leave d.Z a m hm⟩
      refine Eq.trans ?_ (hin x hx y (.inl s)).symm
      apply (columns d.H a x hx y y).injective
      unfold target
      rw [LinearEquiv.apply_symm_apply]
      funext l
      obtain ⟨v,hv,gv⟩ := hG s y y l
      have e : v = inputCol d a s y y l := by
        obtain ⟨h₀,h₁⟩ := (horizontal_input d s a y y l).choose_spec
        apply Subtype.ext
        funext z
        by_cases hz : z ∈ d.P.U a
        · exact (gv z hz).1.trans (h₁ z hz).symm
        exact (hv z hz).trans (h₀ z hz).symm
      subst v
      rw [columns_apply]
      exact (gv x hx).2
    exact (hF s m hm).trans (hout m hm (.inl s)).symm
  have hs : u = ∑ j, (t j).change.sym (t j).limit := by
    funext m ξ
    apply LinearMap.ext
    intro v
    simp only [Finset.sum_apply,LinearMap.sum_apply]
    by_cases hm : m ∈ d.Z.region a
    · obtain ⟨x,hx,y,rfl⟩ : ∃ x ∈ d.P.U a, ∃ y, d.Z.enter a (x,y) = m :=
        ⟨_,hm,_,LiftBundleGeometry.Results.enter_leave d.Z a m hm⟩
      refine Eq.trans ?_ (hin x hx y (.inr (ξ,v))).symm
      apply (columns d.H a x hx y y).injective
      unfold target
      rw [LinearEquiv.apply_symm_apply]
      funext l
      rw [columns_apply]
      exact hi x hx y l ξ v
    rw [ho m hm]
    exact (hout m hm (.inr (ξ,v))).symm
  obtain ⟨H,hH,hE⟩ := assemble_values slices partialActions t F u rapid hr hv hs
  refine ⟨H,hE,fun s => ?_⟩
  unfold HorizontalFormula
  rw [hH]
  exact ⟨hF s,hG s⟩

def desired (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E') (x : d.X)
    (hx : x ∈ d.P.U a) (y b : d.F) (p : Probe d (d.Z.enter a (x,y))) (l : Fin d.V.rank) :
    d.E'.fiber x :=
  match p with
  | .inl s => (A (inputCol d a s y b l)).val x
  | .inr (ξ,v) => (d.P.φ a x : ℂ) • zeroAxis σ x (HorizontalCov d.Z a x y ξ)
        (d.D.col a x hx y b v l)

theorem target_col (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E') (x : d.X)
    (hx : x ∈ d.P.U a) (y b : d.F) (p : Probe d (d.Z.enter a (x,y))) (l : Fin d.V.rank) :
    columns d.H a x hx y b (target d a A σ x hx y p) l =
      (d.P.φ a x : ℂ) • desired d a A σ x hx y b p l := by
  rcases p with s | ⟨ξ,v⟩
  · obtain ⟨t,_,ht⟩ := horizontal_output d A s a
    have eq (c : d.F) (k : Fin d.V.rank) :
        columns d.H a x hx y c (t _) k =
          (d.P.φ a x : ℂ) • (A (inputCol d a s y c k)).val x := by
      obtain ⟨w,hw,gw⟩ := ht y c k
      have e : w = inputCol d a s y c k := by
        obtain ⟨h₀,h₁⟩ := (horizontal_input d s a y c k).choose_spec
        apply Subtype.ext
        funext z
        by_cases hz : z ∈ d.P.U a
        · exact (gw z hz).1.trans (h₁ z hz).symm
        exact (hw z hz).trans (h₀ z hz).symm
      subst w
      rw [columns_apply]
      exact (gw x hx).2
    have e : target d a A σ x hx y (.inl s) = t _ := by
      apply (columns d.H a x hx y y).injective
      unfold target
      rw [LinearEquiv.apply_symm_apply]
      exact funext fun k => (eq y k).symm
    rw [e]
    exact eq b l
  · rw [columns_change]
    unfold target desired
    simp only [LinearEquiv.apply_symm_apply,← columns_apply]
    rw [columns_change d.D a x hx y b v l,map_sum,Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_comm, sq,mul_smul]

variable (C : Presentation d.E d.E') (D : Presentation d.V d.V')
    (i : C.atlas.Index) (b : D.atlas.Index)

def scalar (c : Coefficient C i) (l : Fin d.V.rank)
    (x : d.X) (_hx : x ∈ d.P.U a) (y : d.F) (p : Probe d (d.Z.enter a (x,y))) : ℂ :=
  match p with
  | .inl s => c.read d.hX (inputCol d a s y (D.center b) l) (C.atlas.chart i (C.base x))
  | .inr (ξ,v) => (d.P.φ a x : ℂ) * c.principal x (HorizontalCov d.Z a x y ξ)
      (d.D.col a x _hx y (D.center b) v l)

def inside (x : d.X) (y : d.F) :=
  C.base x ∈ (C.atlas.chart i).source ∧ D.base y ∈ (D.atlas.chart b).source

def injectRow (x : d.X) (y : d.F) (r : Fin d.E'.rank) (l : Fin d.V.rank) : d.H.total.fiber (d.Z.enter a (x,y)) :=
  (d.H.frame (C.center i) (D.center b) (d.P.sec a x) y).symm
    (Pi.single r (Pi.single l 1))

open Classical in
def contribution (w : d.M → ℂ) (ψ : TestSpace (patch D.atlas b))
    (r : Fin d.E'.rank) (l : Fin d.V.rank) (c : Coefficient C i) : FieldAt d a :=
  fun x hx y p => if inside d C D i b x y then
    (w (d.Z.enter a (x,y)) * ψ (D.atlas.chart b (D.base y)) *
      scalar d a C D i b c l x hx y p) • injectRow d a C D i b x y r l
    else 0

def BlockLaw (χ : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b))
    (w : d.M → ℂ) :=
  ∀ x ∈ d.P.U a, ∀ y, inside d C D i b x y →
    w (d.Z.enter a (x,y)) * ψ (D.atlas.chart b (D.base y)) * χ (C.atlas.chart i (C.base x)) =
    (d.P.φ a x : ℂ) * ψ (D.atlas.chart b (D.base y)) * χ (C.atlas.chart i (C.base x))

def block (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E')
    (χ : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b)) : FieldAt d a :=
  fun x hx y p => (liftCut C.atlas i χ (C.base x) *
    liftCut D.atlas b ψ (D.base y)) • target d a A σ x hx y p

theorem frame_sum_row (x : d.X) (y : d.F) (u : d.H.total.fiber (d.Z.enter a (x,y))) :
    (∑ r, ∑ l, d.H.frame (C.center i) (D.center b) (d.P.sec a x) y u r l •
      injectRow d a C D i b x y r l) = u := by
  apply (d.H.frame (C.center i) (D.center b) (d.P.sec a x) y).injective
  funext r l
  unfold Associated.enter
  simp [injectRow,map_sum,Finset.sum_apply,Pi.single_apply,ite_apply]

/-- Reconstruct the tensor in the chosen pair of frames, summing the active
coefficients before removing the auxiliary output cutoff. -/
theorem row_sum (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E')
    (χ : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b))
    (w : d.M → ℂ) (hw : BlockLaw d a C D i b χ ψ w)
    (J : Fin d.E'.rank → Type) [∀ r, Fintype (J r)]
    (c : ∀ r, J r → Coefficient C i)
    (ha : ∀ r (s : d.E.sections) z, z ∈ patch C.atlas i →
      χ z * chartComponent C d.E' i (A s) r z = ∑ j, (c r j).read d.hX s z)
    (hs : ∀ r x, C.base x ∈ (C.atlas.chart i).source → ∀ ξ v,
      χ (C.atlas.chart i (C.base x)) * d.E'.coord (C.center i) x (zeroAxis σ x ξ v) r =
        ∑ j, (c r j).principal x ξ v)
    (x : d.X) (hx : x ∈ d.P.U a) (y : d.F) (p : Probe d (d.Z.enter a (x,y))) :
    (∑ r, ∑ l, ∑ j, contribution d a C D i b w ψ r l (c r j) x hx y p) =
      block d a C D i b A σ χ ψ x hx y p := by
  classical
  by_cases h : inside d C D i b x y
  · have e (r : Fin d.E'.rank) (l : Fin d.V.rank) :
        (∑ j, scalar d a C D i b (c r j) l x hx y p) =
          χ (C.atlas.chart i (C.base x)) *
            d.E'.coord (C.center i) x (desired d a A σ x hx y (D.center b) p l) r := by
      rcases p with s | ⟨ξ,v⟩
      · simp only [scalar,desired]
        rw [← ha _ _ _ ((C.atlas.chart i).map_source h.1)]
        unfold chartComponent
        dsimp only
        rw [(C.atlas.chart i).left_inv h.1,C.base.symm_apply_apply]
      simp only [scalar,desired,← Finset.mul_sum,map_smul,Pi.smul_apply,smul_eq_mul]
      rw [← hs _ _ h.1]
      ring
    unfold block
    rw [← frame_sum_row d a C D i b x y (target d a A σ x hx y p)]
    simp only [contribution,h,ite_true,liftCut,indicator_of_mem h.1,indicator_of_mem h.2,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_smul,← Finset.mul_sum,e,smul_smul]
    have eq := congrArg (fun z => d.E'.coord (C.center i) x z r)
      (target_col d a A σ x hx y (D.center b) p l)
    simp only [columns_apply,col_coord,map_smul,Pi.smul_apply,smul_eq_mul] at eq
    congr 1
    change _ = _ * d.V.coord _ _ (d.H.rows _ _ _ _ r) l
    rw [eq,← mul_assoc,hw x hx y h]
    ring
  simp only [contribution,h,ite_false,Finset.sum_const_zero,block,liftCut]
  rcases not_and_or.mp h with h'|h'
  · rw [indicator_of_notMem h',zero_mul,zero_smul]
  rw [indicator_of_notMem h',mul_zero,zero_smul]

def CanPlace (rapid : Prop) : Prop :=
  ∀ (χ : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b)),
    ∃ w, BlockLaw d a C D i b χ ψ w ∧
    ∀ r l (c : Coefficient C i), (rapid → JointExpansions.AN19.Smoothing univ c.d) →
      Built d a rapid (contribution d a C D i b w ψ r l c)

theorem build_block (hp : CanPlace d a C D i b rapid)
    (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E')
    (χ : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b))
    (h : ∀ r, Row (C := C) d.hX A σ rapid i r χ) :
    Built d a rapid (block d a C D i b A σ χ ψ) := by
  obtain ⟨w,hw,hc⟩ := hp χ ψ
  choose J I c hr ha hs using h
  let f := fun r l j => contribution d a C D i b w ψ r l (c r j)
  refine built_sum (fun r x hx y p => ∑ l, ∑ j, f r l j x hx y p) ?_
    (row_sum d a C D i b A σ χ ψ w hw J c ha hs)
  intro r
  refine built_sum (fun l x hx y p => ∑ j, f r l j x hx y p) ?_ (by intros; rfl)
  intro l
  exact built_sum (f r l) (fun j => hc r l _ (fun h => hr r h j)) (by intros; rfl)

def PlacementLaw (d : BundleData) :=
  ∀ a C D i b rapid, CanPlace d a C D i b rapid

theorem build_target (hp : PlacementLaw d)
    (sep : LiftApproximation.Spec.separateEntries)
    (diag : LiftApproximation.Spec.diagonalEntry) (rect : LiftApproximation.Spec.smoothRectangle)
    (A : Action d.E d.E') (σ : Psi.Symbol d.E d.E')
    (h : (PrincipalSymbol 1 A σ ∧ ¬ rapid) ∨ (Psi.Smoothing A ∧ σ = 0)) :
    Built d a rapid (target d a A σ) := by
  obtain ⟨C,J,hJ⟩ := finite_rows d.hX sep diag rect h
  obtain ⟨D,_⟩ := d.pb
  let := d.hF.1
  let : CompactSpace D.atlas.Base := D.base.compactSpace
  obtain ⟨K⟩ := ClosedDuality.localization D.atlas
  let f := fun k l => block d a C D (J.idx k) (K.idx l) A σ (J.cut k) (K.cut l)
  refine built_sum (fun k x hx y p => ∑ l, f k l x hx y p) ?_ ?_
  · intro k
    exact built_sum (f k) (fun l => build_block d a C D _ _ (hp _ _ _ _ _ _) A σ _ _
      (hJ k)) (by intros; rfl)
  intro x hx y p
  simp only [f,block,← Finset.sum_smul,← Finset.mul_sum]
  rw [show ∑ l, liftCut D.atlas (K.idx l) (K.cut l) (D.base y) = 1 from K.unity _,← Finset.sum_mul,
    show ∑ k, liftCut C.atlas (J.idx k) (J.cut k) (C.base x) = 1 from J.unity _,mul_one,one_smul]

theorem assemble_horizontal (hp : PlacementLaw d)
    (slices : LiftApproximation.Spec.slices)
    (diag : LiftApproximation.Spec.diagonalEntry) (sep : LiftApproximation.Spec.separateEntries)
    (rect : LiftApproximation.Spec.smoothRectangle) (pa : LiftApproximation.Spec.partialActions) :
    (∃ (H : Action d.D.total d.H.total) (h : Psi.Symbol d.D.total d.H.total),
      (∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
        H s = ∑ i, u i ∧ ∀ i, HorizontalFormula d d.A s (u i) i) ∧
      (∃ u : Fin d.P.n → Psi.Symbol d.D.total d.H.total, h = ∑ i, u i ∧
        ∀ i, (∀ m ∉ d.Z.region i, ∀ ξ, u i m ξ = 0) ∧
          ∀ x (hx : x ∈ d.P.U i) y b l ξ v,
            d.H.col i x hx y b (u i _ ξ v) l =
              ((d.P.φ i x : ℂ)^2) • zeroAxis d.α x (HorizontalCov d.Z i x y ξ)
                (d.D.col i x hx y b v l)) ∧
      LocalExpansion H h False) ∧
    (∀ A : Action d.E d.E', Psi.Smoothing A →
      ∃ H : Action d.D.total d.H.total, LocalExpansion H 0 True ∧
        ∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
          H s = ∑ i, u i ∧ ∀ i, HorizontalFormula d A s (u i) i) := by
  constructor
  · obtain ⟨u,hu⟩ := horizontal_symbol d
    choose P hP eP using fun i => finish_patch d i slices pa d.A d.α
      (build_target d i (rapid := False) hp sep diag rect d.A d.α (Or.inl ⟨d.pa,id⟩))
      (u i) (hu i).1 (fun x hx y => (hu i).2 x hx y y)
    exact ⟨∑ i, P i,∑ i, u i,fun s => ⟨fun i => P i s,LinearMap.sum_apply _ _ _,fun i =>
      eP i s⟩,⟨u,rfl,hu⟩,expansion_sum hP⟩
  intro A hA
  choose P hP eP using fun i => finish_patch d i slices pa A 0
    (build_target d i (rapid := True) hp sep diag rect A 0 (Or.inr ⟨hA,rfl⟩))
    0 (by intros; rfl) (by intros; simp [zeroAxis,← columns_apply])
  exact ⟨∑ i, P i,by simpa using expansion_sum hP,fun s => ⟨fun i => P i s,
    LinearMap.sum_apply _ _ _,fun i => eP i s⟩⟩

abbrev rect := rectangle C D (d.P.U a ×ˢ univ) i b
abbrev area := d.Z.enter a '' rect d a C D i b

theorem rect_open : IsOpen (rect d a C D i b) :=
  ((d.P.opened a).prod isOpen_univ).inter
    (((C.atlas.chart i).open_source.preimage C.base.continuous).prod
      ((D.atlas.chart b).open_source.preimage D.base.continuous))

theorem leave_enter (x : d.X) (hx : x ∈ d.P.U a) (y : d.F) :
    d.Z.leave a (d.Z.enter a (x,y)) = (x,y) := by
  obtain ⟨e,hs,_,hf,hg⟩ := LiftBundleGeometry.Results.charts d.Z a
  rw [← hg,← hf]
  exact e.left_inv (by rw [hs]; exact ⟨hx,trivial⟩)

theorem area_iff (m : d.M) :
    m ∈ area d a C D i b ↔ m ∈ d.Z.region a ∧ d.Z.leave a m ∈ rect d a C D i b := by
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    rw [leave_enter d a x h.1.1]
    refine ⟨?_,h⟩
    change d.Z.base (d.Z.enter a (x,y)) ∈ d.P.U a
    rw [LiftBundleGeometry.Results.enter_base _ _ _ h.1.1]
    exact h.1.1
  exact fun h => ⟨_,h.2,LiftBundleGeometry.Results.enter_leave _ _ _ h.1⟩

theorem area_open : IsOpen (area d a C D i b) := by
  rw [show area d a C D i b = d.Z.region a ∩ d.Z.leave a ⁻¹' rect d a C D i b from
    Set.ext (area_iff d a C D i b)]
  exact (LiftBundleGeometry.Results.leave_smooth d.Z a).continuousOn.isOpen_inter_preimage
    (LiftBundleGeometry.Results.region_open _ _) (rect_open d a C D i b)
include g in

theorem bump {K : Set d.M} (hc : IsCompact K) (hs : K ⊆ area d a C D i b) :
    ∃ w : d.M → ℂ, ScalarOn d.M univ w ∧ tsupport w ⊆ area d a C D i b ∧
      ∀ m ∈ K, w m = 1 := by
  let := g.closed.1
  obtain ⟨W,hW,hsub,hcl⟩ := normal_exists_closure_subset hc.isClosed (area_open d a C D i b) hs
  obtain ⟨f,hf,hz,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior d.M.model
    (n := ⊤) hc.isClosed (t := W) (by rwa [hW.interior_eq])
  refine ⟨fun m => (f m : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
    f.contMDiff.contMDiffOn,(closure_mono ?_).trans hcl,?_⟩
  · intro m hm
    by_contra hn
    exact hm (by simp [hz m hn])
  intro m hm
  dsimp only
  rw [Filter.Eventually.self_of_nhds (hf.filter_mono (nhds_le_nhdsSet hm)),Complex.ofReal_one]

local instance complexMul : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
  ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
    (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩

/-- Pull a smooth matrix component back along the inverse product chart.
Off the closed support of the multiplier the extension is locally zero. -/
theorem weighted (w : d.M → ℂ) (hw : ScalarOn d.M univ w)
    (hs : tsupport w ⊆ area d a C D i b) (U : Set d.M) (f : d.M → ℂ)
    (v : d.X × d.F → ℂ)
    (hv : ContMDiffOn (d.X.model.prod d.F.model) 𝓘(ℝ, ℂ) ∞ v
      (rect d a C D i b ∩ d.Z.enter a ⁻¹' U))
    (he : ∀ x ∈ d.P.U a, ∀ y, f (d.Z.enter a (x,y)) = w (d.Z.enter a (x,y)) * v (x,y))
    (ho : ∀ m ∉ d.Z.region a, f m = 0) : ScalarOn d.M U f := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro m _
  by_cases hm : m ∈ tsupport w
  · refine ⟨_,area_open d a C D i b,hs hm,?_⟩
    have h (z) (hz : z ∈ U ∩ area d a C D i b) := (area_iff d a C D i b z).mp hz.2
    refine ContMDiffOn.congr ((hw.mono (subset_univ _)).mul (hv.comp
      ((LiftBundleGeometry.Results.leave_smooth d.Z a).mono (fun z hz => (h z hz).1))
      (fun z hz => ⟨(h z hz).2,?_⟩))) ?_
    · change d.Z.enter a (d.Z.leave a z) ∈ U
      rw [LiftBundleGeometry.Results.enter_leave _ _ _ (h z hz).1]
      exact hz.1
    intro z hz
    have e := he (d.Z.base z) (h z hz).1 (d.Z.read a z)
    change f (d.Z.enter a (d.Z.leave a z)) = w (d.Z.enter a (d.Z.leave a z)) * v (d.Z.leave a z) at e
    rwa [LiftBundleGeometry.Results.enter_leave _ _ _ (h z hz).1] at e
  refine ⟨_,(isClosed_tsupport w).isOpen_compl,hm,?_⟩
  refine ContMDiffOn.congr (f := fun _ => (0:ℂ)) contMDiffOn_const ?_
  intro z hz
  by_cases h : z ∈ d.Z.region a
  · obtain ⟨x,hx,y,rfl⟩ : ∃ x ∈ d.P.U a, ∃ y, d.Z.enter a (x,y) = z :=
      ⟨_,h,_,LiftBundleGeometry.Results.enter_leave d.Z a z h⟩
    rw [he x hx y,image_eq_zero_of_notMem_tsupport (show d.Z.enter a (x,y) ∉ tsupport w from hz.2),
      zero_mul]
  exact ho z h

abbrev Line (M : Manifold) := trivialBundle M 1

def readFrame (k : Fin d.E.rank) (l : Fin d.V.rank) (x : d.X) (y : d.F)
    (v : d.D.total.fiber (d.Z.enter a (x,y))) :=
  d.D.frame (C.center i) (D.center b) (d.P.sec a x) y v k l

include g in
theorem input_map (k : Fin d.E.rank) (l : Fin d.V.rank)
    (w : d.M → ℂ) (hw : ScalarOn d.M univ w) (hs : tsupport w ⊆ area d a C D i b) :
    ∃ L : Spatial.Map d.D.total (Line d.M), ∀ x ∈ d.P.U a, ∀ y v,
      L.val (d.Z.enter a (x,y)) v 0 = w (d.Z.enter a (x,y)) * readFrame d a C D i b k l x y v := by
  obtain ⟨L,ho,he⟩ := extend_product d a
    (W := fun m => d.D.total.fiber m →ₗ[ℂ] (Fin 1 → ℂ)) (fun x _ y =>
      LinearMap.pi fun _ => w (d.Z.enter a (x,y)) •
        (LinearMap.proj l).comp ((LinearMap.proj k).comp
          (d.D.frame (C.center i) (D.center b) (d.P.sec a x) y).toLinearMap))
  refine ⟨⟨L,?_⟩,?_⟩
  · intro z c u j
    refine weighted d a C D i b w hw hs _ _
      (fun p => readFrame d a C D i b k l p.1 p.2 ((d.D.total.coord c _).symm u)) ?_ ?_ ?_
    · apply ((g.src a (C.center i) (D.center b) c).1 u k l).mono
      exact fun p h => ⟨h.1.1.1,(C.domain i _ h.1.2.1).1.2,(D.domain b _ h.1.2.2).1.2,h.2.2⟩
    · intro x hx y
      rw [he x hx y]
      rfl
    intro m hm
    rw [ho m hm]
    rfl
  intro x hx y v
  change L _ v 0 = _
  rw [he x hx y]
  rfl

include g in
theorem output_map (r : Fin d.E'.rank) (l : Fin d.V.rank)
    (w : d.M → ℂ) (hw : ScalarOn d.M univ w) (hs : tsupport w ⊆ area d a C D i b) :
    ∃ L : Spatial.Map (Line d.M) d.H.total, (∀ m ∉ d.Z.region a, L.val m = 0) ∧
      ∀ x ∈ d.P.U a, ∀ y v, L.val (d.Z.enter a (x,y)) v =
        (w (d.Z.enter a (x,y)) * v 0) • injectRow d a C D i b x y r l := by
  obtain ⟨L,ho,he⟩ := extend_product d a
    (W := fun m => (Fin 1 → ℂ) →ₗ[ℂ] d.H.total.fiber m) (fun x _ y =>
      (w (d.Z.enter a (x,y)) • (LinearMap.proj 0)).smulRight (injectRow d a C D i b x y r l))
  refine ⟨⟨L,?_⟩,ho,?_⟩
  · intro c z u j
    refine weighted d a C D i b w hw hs _ _
      (fun p => u (0 : Fin 1) * d.H.total.coord c _ (injectRow d a C D i b p.1 p.2 r l) j) ?_ ?_ ?_
    · refine contMDiffOn_const.mul (((g.hor a (C.center i) (D.center b) c).2
        (Pi.single r (Pi.single l 1)) j).mono ?_)
      exact fun p h => ⟨h.1.1.1,(C.domain i _ h.1.2.1).2,(D.domain b _ h.1.2.2).1.2,h.2.1⟩
    · intro x hx y
      rw [he x hx y]
      change d.H.total.coord c _ ((w _ * u (0 : Fin 1)) • injectRow d a C D i b x y r l) j = _
      rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
    intro m hm
    rw [ho m hm]
    change d.H.total.coord c m 0 j = _
    rw [map_zero]
    rfl
  intro x hx y v
  change L _ v = _
  rw [he x hx y]
  rfl

open LocalCalculus BundleProductKernel

/-- Absorb the inner principal cutoff into the active test. This also places
its support inside the principal chart, even for a separate input chart. -/
def restricted (η : TestSpace (patch C.atlas i)) : TestSpace (patch C.atlas i) :=
  localPiece η (fun z => (d.P.φ a (backPoint C i z) : ℂ)) (by
    intro z hz
    have h := (contMDiffOn_univ.mp (d.P.scalar a)).contMDiffAt.comp z
      (smoothBack C d.hX i hz)
    exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp z h).contDiffAt.contDiffWithinAt)

theorem restricted_support (η : TestSpace (patch C.atlas i)) {z}
    (hz : z ∈ tsupport (restricted d a C i η)) : backPoint C i z ∈ d.P.U a := by
  apply d.P.supp a
  by_contra hn
  have he := (smoothBack C d.hX i ((restricted d a C i η).tsupport_subset hz)).continuousAt
  suffices z ∉ tsupport (restricted d a C i η) from this hz
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [he ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with t ht
  change η t * (d.P.φ a (backPoint C i t) : ℂ) = 0
  rw [image_eq_zero_of_notMem_tsupport (show backPoint C i t ∉ tsupport (d.P.φ a) from ht)]
  simp

theorem back_eq {M : Manifold} {G H : SmoothBundle M ℂ} (A : Presentation G H)
    (j : A.atlas.Index) {z} (hz : z ∈ patch A.atlas j) :
    A.atlas.chart j (A.base (backPoint A j z)) = z := by
  unfold backPoint
  rw [A.base.apply_symm_apply,(A.atlas.chart j).right_inv hz]

def coordsBack (p : E d.X.dim × E d.F.dim) := (backPoint C i p.1,backPoint D b p.2)

include g in
theorem frame_bump (η : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b)) :
    ∃ w : d.M → ℂ, ScalarOn d.M univ w ∧ tsupport w ⊆ area d a C D i b ∧
      ∀ z ∈ tsupport (restricted d a C i η), ∀ t ∈ tsupport ψ,
        w (d.Z.enter a (backPoint C i z,backPoint D b t)) = 1 := by
  let S := tsupport (restricted d a C i η) ×ˢ tsupport ψ
  have hS : IsCompact S := (restricted d a C i η).hasCompactSupport.prod ψ.hasCompactSupport
  have h : MapsTo (coordsBack d C D i b) S (rect d a C D i b) :=
    fun p hp => ⟨⟨restricted_support d a C i η hp.1,trivial⟩,
      back_mem C i ((restricted d a C i η).tsupport_subset hp.1),
      back_mem D b (ψ.tsupport_subset hp.2)⟩
  have hc : ContinuousOn (coordsBack d C D i b) S := by
    intro p hp
    exact (((smoothBack C d.hX i ((restricted d a C i η).tsupport_subset hp.1)).continuousAt.comp
      continuousAt_fst).prodMk ((smoothBack D d.hF b (ψ.tsupport_subset hp.2)).continuousAt.comp
        continuousAt_snd)).continuousWithinAt
  obtain ⟨w,hw,hs,he⟩ := bump d g a C D i b
    (hS.image_of_continuousOn ((LiftBundleGeometry.Results.enter_smooth d.Z a).continuousOn.comp
      hc (fun p hp => (h hp).1))) (image_comp _ _ _ ▸ image_mono h.image_subset)
  exact ⟨w,hw,hs,fun z hz t ht => he _ ⟨(z,t),⟨hz,ht⟩,rfl⟩⟩

include g in
theorem output_weight (χ : TestSpace (patch C.atlas i)) (ψ : TestSpace (patch D.atlas b)) :
    ∃ w : d.M → ℂ, ScalarOn d.M univ w ∧ tsupport w ⊆ area d a C D i b ∧
      BlockLaw d a C D i b χ ψ w := by
  obtain ⟨u,hu,hs,he⟩ := frame_bump d g a C D i b χ ψ
  let w := fun m => u m * (d.P.φ a (d.Z.base m) : ℂ)
  have hf : ScalarOn d.X univ (fun x => (d.P.φ a x : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (d.P.scalar a)
  refine ⟨w,hu.mul (hf.comp (ContMDiff.contMDiffOn d.Z.baseSmooth) (mapsTo_univ _ _)),
    tsupport_mul_subset_left.trans hs,?_⟩
  intro x hx y h
  unfold w
  rw [LiftBundleGeometry.Results.enter_base _ _ _ hx]
  by_cases hz : χ (C.atlas.chart i (C.base x)) * (d.P.φ a x : ℂ) = 0
  · rcases mul_eq_zero.mp hz with h'|h' <;> simp [h']
  by_cases ht : ψ (D.atlas.chart b (D.base y)) = 0
  · simp [ht]
  have hη : C.atlas.chart i (C.base x) ∈ tsupport (restricted d a C i χ) := by
    apply subset_tsupport
    change χ _ * (d.P.φ a (backPoint C i (C.atlas.chart i (C.base x))) : ℂ) ≠ 0
    rwa [back_chart C i h.1]
  have e := he _ hη _ (subset_tsupport ψ ht)
  rw [back_chart C i h.1,back_chart D b h.2] at e
  rw [e,one_mul]

theorem evaluated (η : TestSpace (patch C.atlas i)) (k : Fin d.E.rank)
    (s : d.D.total.sections) (y : d.F) (l : Fin d.V.rank) (z : E d.X.dim) :
    input d.hX C i η k (inputCol d a s y (D.center b) l) z =
      restricted d a C i η z * readFrame d a C D i b k l (backPoint C i z) y (s.val _) := by
  let x := backPoint C i z
  change η z * d.E.coord (C.center i) x ((inputCol d a s y (D.center b) l).val x) k =
    η z * (d.P.φ a x : ℂ) * _
  obtain ⟨ho,hi⟩ := (horizontal_input d s a y (D.center b) l).choose_spec
  unfold inputCol
  by_cases hx : x ∈ d.P.U a
  · rw [hi x hx,map_smul,Pi.smul_apply,smul_eq_mul,col_coord,mul_assoc]
    rfl
  have hz := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (d.P.φ a) from
    fun h => hx (d.P.supp a h))
  rw [ho x hx,hz,map_zero]
  simp

def trim (c : Coefficient C i) : Coefficient C i :=
  { c with η := restricted d a C c.j c.η }

theorem principal_value (c : Coefficient C i) (l : Fin d.V.rank)
    (x : d.X) (hx : x ∈ d.P.U a) (y : d.F) (hi : C.base x ∈ (C.atlas.chart i).source)
    (ξ : Cotangent d.M (d.Z.enter a (x,y))) (v : d.D.total.fiber (d.Z.enter a (x,y))) :
    scalar d a C D i b c l x hx y (.inr (ξ,v)) =
      normalized c.e (C.atlas.chart i (C.base x),
        LocalCalculus.covector C i x (HorizontalCov d.Z a x y ξ)) *
        restricted d a C c.j c.η (C.atlas.chart i (C.base x)) *
        readFrame d a C D c.j b c.b l x y v := by
  simp only [scalar,Coefficient.principal_eq]
  rcases c.kind with ⟨_,he⟩ | ⟨hj,_⟩
  · simp [he,LiftApproximation.normalized]
  have eq : restricted d a C c.j c.η (C.atlas.chart i (C.base x)) =
      c.η (C.atlas.chart i (C.base x)) * (d.P.φ a x : ℂ) := by
    change c.η _ * (d.P.φ a (backPoint C c.j (C.atlas.chart i (C.base x))) : ℂ) = _
    rw [show backPoint C c.j (C.atlas.chart i (C.base x)) = x by rw [hj,back_chart C i hi]]
  rw [eq,col_coord,show readFrame d a C D c.j b c.b l x y v = readFrame d a C D i b c.b l x y v by rw [hj]]
  change _ = _ * d.V.coord (D.center b) y (d.D.rows (C.center i) (d.P.sec a x) y v c.b) l
  ring


theorem value_on (t : Term d.D.total d.H.total) (s : d.D.total.sections) (m : d.M)
    (h : t.piece.C.base (t.change.e m) ∈
      (t.piece.C.atlas.chart (t.piece.W.idx t.piece.k)).source)
    (z : E t.N.dim) (hz : t.piece.C.atlas.chart (t.piece.W.idx t.piece.k)
      (t.piece.C.base (t.change.e m)) = z)
    (u : Tests t.piece.p)
    (hu : ∀ w, u w = testValue t s (t.piece.axes.coord.symm (w,t.piece.axes.passive z))) :
    value t s m = t.change.left m ((t.R.coord (t.piece.C.center (t.piece.W.idx t.piece.k))
      (t.change.e m)).symm (fun l => if l = t.piece.r then
        t.piece.W.outCut t.piece.k z * Op t.piece.a u (t.piece.axes.active z) else 0)) := by
  classical
  have ht : ∃ u : Tests t.piece.p, ∀ w, u w =
      testValue t s (t.piece.axes.coord.symm (w,t.piece.axes.passive z)) := ⟨u,hu⟩
  have e : ht.choose = u := TestFunction.ext fun w => (ht.choose_spec w).trans (hu w).symm
  unfold value
  dsimp only
  rw [ite_eq_left h,hz,dite_eq_left ht,e]

theorem run_zero (t : Term d.D.total d.H.total) (m : d.M) (h : t.change.left m = 0)
    (p : Probe d m) : run d t m p = 0 := by
  classical
  rcases p with s|⟨ξ,v⟩
  · simp [run,value,h]
  simp [run,Transport.sym,h]

theorem components {n p q : ℕ} (A : ProductChart n p q) (z : E p) (t : E q) :
    A.active (A.coord.symm (z,t)) = z ∧ A.passive (A.coord.symm (z,t)) = t := by
  have e := (A.components (A.coord.symm (z,t))).symm.trans (A.coord.apply_symm_apply _)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

variable (c : Coefficient C i) (ψ : TestSpace (patch D.atlas b))
    (K : Set d.M)
abbrev ChartRealization := Realization C D (d.P.U a ×ˢ univ) (d.Z.enter a) i c.j b g.horizontal K 1 1

variable (R : ChartRealization d g a C D i b c K)
    (L : Spatial.Map d.D.total (Line d.M)) (Z : Spatial.Map (Line d.M) d.H.total)

theorem within : R.axes.coord.symm '' (tsupport (restricted d a C c.j c.η) ×ˢ tsupport (whole ψ))
    ⊆ patch R.atlas.atlas R.inIdx := by
  apply R.withinPatch (restricted d a C c.j c.η) ψ
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  have hz' := (restricted d a C c.j c.η).tsupport_subset hz
  have ht' := ψ.tsupport_subset ht
  refine ⟨(backPoint C c.j z,backPoint D b t),
    ⟨⟨restricted_support d a C c.j c.η hz,trivial⟩,back_mem C _ hz',back_mem D _ ht'⟩,?_⟩
  exact Prod.ext (back_eq C _ hz') (back_eq D _ ht')

def place (k : Fin R.count) :
    Placement (trim d a C i c) d.D.total d.H.total (Line R.N) (Line R.N) d.F.dim where
  closed := R.closed
  axes := R.axes
  atlas := R.atlas
  cuts := R.cuts
  k := R.slot k
  j := R.inIdx
  diagonal h := (R.diagonal h).trans (R.index k).symm
  passive := whole ψ
  withinPatch := within d g a C D i b c ψ K R
  input := (0 : Fin 1)
  output := (0 : Fin 1)
  change := Spatial.factors R.change L Z
  compatible := Spatial.factors_compatible g.closed R.change R.compatible L Z


variable (l : Fin d.V.rank) (r : Fin d.E'.rank) (w : d.M → ℂ)

def Reads :=
  ∀ x ∈ d.P.U a, ∀ y, restricted d a C c.j c.η (C.atlas.chart c.j (C.base x)) ≠ 0 →
    ψ (D.atlas.chart b (D.base y)) ≠ 0 → inside d C D c.j b x y →
    ∀ v, L.val (d.Z.enter a (x,y)) v 0 = readFrame d a C D c.j b c.b l x y v

def Writes := ∀ x ∈ d.P.U a, ∀ y v, Z.val (d.Z.enter a (x,y)) v =
  (w (d.Z.enter a (x,y)) * v 0) • injectRow d a C D i b x y r l

theorem reads_exists (g : ProductFrames d) :
    ∃ L, Reads d a C D i b c ψ L l := by
  obtain ⟨u,hu,hs,he⟩ := frame_bump d g a C D c.j b c.η ψ
  obtain ⟨L,hL⟩ := input_map d g a C D c.j b c.b l u hu hs
  refine ⟨L,?_⟩
  intro x hx y hz ht h v
  have e := he _ (subset_tsupport _ hz) _ (subset_tsupport _ ht)
  rw [back_chart C c.j h.1,back_chart D b h.2] at e
  rw [hL x hx y v,e,one_mul]

local notation "P₀" => place d g a C D i b c ψ K R L Z
local notation "η₀" => restricted d a C c.j c.η
local notation "X₀" => fun x => C.atlas.chart i (C.base x)
local notation "Y₀" => fun y => D.atlas.chart b (D.base y)

/-- Freeze the passive coordinate. The tensor test leaves the passive partition
weight times the active test of the extended column. -/
theorem test_eval (hL : Reads d a C D i b c ψ L l)
    (k : Fin R.count) (s : d.D.total.sections) (y : d.F)
    (hy : D.base y ∈ (D.atlas.chart b).source) (z : E d.X.dim) :
    testValue (P₀ k).term s (R.axes.coord.symm (z,Y₀ y)) =
      ψ (Y₀ y) * input d.hX C c.j c.η c.b (inputCol d a s y (D.center b) l) z := by
  let m := d.Z.enter a (backPoint C c.j z,y)
  let F := Spatial.factors R.change L Z
  let t := R.axes.coord.symm (z,Y₀ y)
  change tensorTest R.axes η₀ (whole ψ) (within d g a C D i b c ψ K R) t *
    chartComponent R.atlas (Line R.N) R.inIdx (F.before s) (0 : Fin 1) t = _
  rw [tensorTest_slice,evaluated d a C D c.j b]
  change (η₀ z * ψ (Y₀ y)) * _ = _
  by_cases hz : η₀ z = 0
  · simp [hz]
  by_cases ht : ψ (Y₀ y) = 0
  · simp [ht]
  have hz' := subset_tsupport η₀ hz
  have hx := restricted_support d a C c.j c.η hz'
  have hi := back_mem C c.j ((η₀).tsupport_subset hz')
  have hp : (backPoint C c.j z,y) ∈ rect d a C D c.j b := ⟨⟨hx,trivial⟩,hi,hy⟩
  obtain ⟨hsrc,hchart⟩ := R.charts c.j R.inIdx (Or.inr ⟨rfl,rfl⟩)
  have hmem := (hsrc m).mpr ⟨_,hp,rfl⟩
  have he : R.atlas.atlas.chart R.inIdx (R.atlas.base (R.change.e m)) = t := by
    rw [(hchart _ hp).1]
    simp only [pairCoord,back_eq C _ ((η₀).tsupport_subset hz'),t]
  have eb : backPoint R.atlas R.inIdx t = R.change.e m :=
    he ▸ back_chart R.atlas R.inIdx hmem
  have e : chartComponent R.atlas (Line R.N) R.inIdx (F.before s) (0 : Fin 1) t =
      readFrame d a C D c.j b c.b l (backPoint C c.j z) y (s.val m) := by
    change (F.before s).val (backPoint R.atlas R.inIdx t) 0 = _
    rw [eb]
    change (F.before s).val (F.e m) 0 = _
    rw [F.input]
    change R.change.right m (L.val m (s.val m)) 0 = _
    rw [R.right]
    exact hL _ hx y (by rwa [back_eq C _ ((η₀).tsupport_subset hz')]) ht ⟨hi,hy⟩ _
  rw [e]
  ring

def weight (k : Fin R.count) (m : d.M) :=
  liftCut R.atlas.atlas (R.cuts.idx (R.slot k)) (R.cuts.outCut (R.slot k))
    (R.atlas.base (R.change.e m))

theorem on_rect (k : Fin R.count) (x : d.X) (hx : x ∈ d.P.U a) (y : d.F)
    (h : inside d C D i b x y) :
    let j := R.cuts.idx (R.slot k)
    let m := d.Z.enter a (x,y)
    let z := R.axes.coord.symm (X₀ x,Y₀ y)
    R.atlas.base (R.change.e m) ∈ (R.atlas.atlas.chart j).source ∧
      R.atlas.atlas.chart j (R.atlas.base (R.change.e m)) = z ∧
      weight d g a C D i b c K R k m = R.cuts.outCut (R.slot k) z ∧
      ∀ ξ : Cotangent d.M m, R.axes.active (WithLp.toLp 2 fun n =>
          ξ ((mfderiv d.M.model R.N.model R.change.e m).inverse
            (chartBasis (R.atlas.center j) (R.change.e m) n))) =
          LocalCalculus.covector C i x (HorizontalCov d.Z a x y ξ) := by
  have hp : (x,y) ∈ rect d a C D i b := ⟨⟨hx,trivial⟩,h⟩
  obtain ⟨hs,hc⟩ := R.charts i (R.cuts.idx (R.slot k)) (Or.inl ⟨rfl,R.index k⟩)
  have hm := (hs _).mpr ⟨_,hp,rfl⟩
  exact ⟨hm,(hc _ hp).1,by
    dsimp only [weight,liftCut]
    rw [indicator_of_mem hm,(hc _ hp).1]
    rfl,(hc _ hp).2⟩

local notation "W₀" => weight d g a C D i b c K R
local notation "B₀" => contribution d a C D i b w ψ r l c

theorem action_eval (hL : Reads d a C D i b c ψ L l) (hZ : Writes d a C D i b Z l r w)
    (k : Fin R.count) (s : d.D.total.sections) (x : d.X) (hx : x ∈ d.P.U a)
    (y : d.F) (h : inside d C D i b x y) :
    value (P₀ k).term s (d.Z.enter a (x,y)) =
      W₀ k (d.Z.enter a (x,y)) • B₀ x hx y (.inl s) := by
  obtain ⟨hm,he,hw,_⟩ := on_rect d g a C D i b c K R k x hx y h
  let m := d.Z.enter a (x,y)
  let z := R.axes.coord.symm (X₀ x,Y₀ y)
  let u := whole (input d.hX C c.j c.η c.b (inputCol d a s y (D.center b) l))
  let v := ψ (Y₀ y) • u
  have hu (t : E d.X.dim) : v t = testValue (P₀ k).term s
      (R.axes.coord.symm (t,R.axes.passive z)) := by
    rw [(components R.axes (X₀ x) (Y₀ y)).2,test_eval d g a C D i b c ψ K R L Z l hL k s y h.2]
    rfl
  rw [value_on d (P₀ k).term s m hm z he v hu]
  let q : Fin 1 → ℂ := fun j => if j = 0 then
    R.cuts.outCut (R.slot k) z * Op c.d v (R.axes.active z) else 0
  change Z.val m (R.change.left m q) = _
  erw [R.left,hZ x hx y]
  have hq : q 0 = W₀ k m * (ψ (Y₀ y) *
      c.read d.hX (inputCol d a s y (D.center b) l) (X₀ x)) := by
    unfold q v
    rw [ite_eq_left rfl,hw,(components R.axes (X₀ x) (Y₀ y)).1,UniformMapping.op_smul]
    rfl
  rw [hq]
  simp only [contribution,h,ite_true,scalar,smul_smul]
  congr 1
  ring

theorem read_principal (hL : Reads d a C D i b c ψ L l)
    (x : d.X) (hx : x ∈ d.P.U a) (y : d.F) (h : inside d C D i b x y)
    (ξ : Cotangent d.M (d.Z.enter a (x,y))) (v : d.D.total.fiber (d.Z.enter a (x,y))) :
    LiftApproximation.normalized c.e (X₀ x,LocalCalculus.covector C i x (HorizontalCov d.Z a x y ξ)) *
        (η₀ (X₀ x) * ψ (Y₀ y)) * L.val (d.Z.enter a (x,y)) v 0 =
      ψ (Y₀ y) * scalar d a C D i b c l x hx y (.inr (ξ,v)) := by
  rw [principal_value d a C D i b c l x hx y h.1]
  rcases c.kind with ⟨_,he⟩ | ⟨hj,_⟩
  · simp [he,LiftApproximation.normalized]
  by_cases hz : η₀ (X₀ x) = 0
  · simp [hz]
  by_cases ht : ψ (Y₀ y) = 0
  · simp [ht]
  have e : C.atlas.chart c.j (C.base x) = X₀ x := by rw [hj]
  rw [hL x hx y (by rwa [e]) ht (by rw [hj]; exact h)]
  ring

/-- The active frequency in the transported chart is the horizontal pullback.
The two spatial factors supply the same cutoffs as for the action. -/
theorem symbol_eval (hL : Reads d a C D i b c ψ L l) (hZ : Writes d a C D i b Z l r w)
    (k : Fin R.count) (x : d.X) (hx : x ∈ d.P.U a) (y : d.F) (h : inside d C D i b x y)
    (ξ : Cotangent d.M (d.Z.enter a (x,y))) (v : d.D.total.fiber (d.Z.enter a (x,y))) :
    (P₀ k).term.change.sym (P₀ k).term.limit _ ξ v =
      W₀ k (d.Z.enter a (x,y)) • B₀ x hx y (.inr (ξ,v)) := by
  obtain ⟨hm,he,hw,hξ⟩ := on_rect d g a C D i b c K R k x hx y h
  let m := d.Z.enter a (x,y)
  let z := R.axes.coord.symm (X₀ x,Y₀ y)
  let μ := ξ.comp (mfderiv d.M.model R.N.model R.change.e m).inverse.toLinearMap
  let q : Fin 1 → ℂ := (P₀ k).term.limit (R.change.e m) μ (L.val m v)
  change Z.val m (R.change.left m ((P₀ k).term.limit (R.change.e m) μ
    (R.change.right m (L.val m v)))) = _
  rw [R.right,hZ x hx y]
  have hq : q (0 : Fin 1) = W₀ k m * (ψ (Y₀ y) * scalar d a C D i b c l x hx y (.inr (ξ,v))) := by
    have e := (entryMap_spec (P₀ k).piece (liftSymbol R.axes.toAxes
      (LiftApproximation.normalized c.e))).2 (R.change.e m) hm μ (L.val m v) (0 : Fin 1)
    dsimp only at e
    refine e.trans ((ite_eq_left (by rfl)).trans ?_)
    let j := R.cuts.idx (R.slot k)
    let t := R.atlas.atlas.chart j (R.atlas.base (R.change.e m))
    change R.cuts.outCut (R.slot k) t * LiftApproximation.normalized c.e
      (R.axes.active t,R.axes.active (WithLp.toLp 2 fun n =>
        ξ ((mfderiv d.M.model R.N.model R.change.e m).inverse
          (chartBasis (R.atlas.center j) (R.change.e m) n)))) *
      tensorTest R.axes η₀ (whole ψ) (within d g a C D i b c ψ K R) t * L.val m v 0 = _
    erw [show t = z from he,hξ ξ,(components R.axes (X₀ x) (Y₀ y)).1,tensorTest_slice,hw,
      ← read_principal d a C D i b c ψ L l hL x hx y h ξ v]
    change _ * _ * (η₀ _ * ψ _) * _ = _
    ring
  erw [R.left]
  change (w m * q 0) • injectRow d a C D i b x y r l = _
  rw [hq]
  simp only [contribution,h,ite_true,smul_smul]
  congr 1
  ring

theorem empty_input (hn : ¬ (rect d a C D c.j b).Nonempty) :
    Built d a rapid B₀ := by
  apply built_zero
  intro x hx y p
  by_cases h : inside d C D i b x y
  · have hz (z) : η₀ z = 0 := by
      by_contra he
      have ht := subset_tsupport η₀ he
      exact hn ⟨(backPoint C c.j z,y),⟨restricted_support d a C c.j c.η ht,trivial⟩,
        back_mem C _ ((η₀).tsupport_subset ht),h.2⟩
    have eq : scalar d a C D i b c l x hx y p = 0 := by
      rcases p with s | ⟨ξ,v⟩
      · let u := whole (input d.hX C c.j c.η c.b (inputCol d a s y (D.center b) l))
        have hu : u = (0 : ℂ) • u := by
          apply TestFunction.ext
          intro z
          change input d.hX C c.j c.η c.b (inputCol d a s y (D.center b) l) z =
            (0 : ℂ) * u z
          rw [evaluated d a C D c.j b,hz,zero_mul,zero_mul]
        change Op c.d u (X₀ x) = 0
        exact (congrArg (fun f => Op c.d f (X₀ x)) hu).trans
          ((UniformMapping.op_smul _ _ _ _).trans (zero_mul _))
      rw [principal_value d a C D i b c l x hx y h.1,hz,mul_zero,zero_mul]
    simp [contribution,h,eq]
  simp [contribution,h]

include R in
theorem realize (hL : Reads d a C D i b c ψ L l) (hZ : Writes d a C D i b Z l r w)
    (ho : ∀ m ∉ d.Z.region a, Z.val m = 0)
    (hs : tsupport w ⊆ area d a C D i b) (hk : tsupport w ⊆ K)
    (hr : rapid → JointExpansions.AN19.Smoothing univ c.d) :
    Built d a rapid B₀ := by
  refine ⟨Fin R.count,inferInstance,fun k => (P₀ k).term,fun h _ => hr h,?_,?_⟩
  · intro m hm p
    apply Finset.sum_eq_zero
    intro k _
    apply run_zero
    change (Z.val m).comp (R.change.left m) = 0
    rw [ho m hm,LinearMap.zero_comp]
  intro x hx y p
  let m := d.Z.enter a (x,y)
  by_cases hw : m ∈ tsupport w
  · have ht := ((area_iff d a C D i b m).mp (hs hw)).2
    rw [leave_enter d a x hx y] at ht
    have h : inside d C D i b x y := ht.2
    have e (k : Fin R.count) : run d (P₀ k).term m p = W₀ k m • B₀ x hx y p := by
      rcases p with s|⟨ξ,v⟩
      · exact action_eval d g a C D i b c ψ K R L Z l r w hL hZ k s x hx y h
      exact symbol_eval d g a C D i b c ψ K R L Z l r w hL hZ k x hx y h ξ v
    exact (Finset.sum_congr rfl (fun k _ => e k)).trans (by
      rw [← Finset.sum_smul,show ∑ k, W₀ k m = 1 from R.unity m (hk hw),one_smul])
  have hw' : w (d.Z.enter a (x,y)) = 0 := image_eq_zero_of_notMem_tsupport hw
  have he : Z.val m = 0 := by
    apply LinearMap.ext
    intro v
    rw [hZ x hx y,hw',zero_mul,zero_smul]
    rfl
  refine Eq.trans (Finset.sum_eq_zero ?_) ?_
  · intro k _
    apply run_zero
    change (Z.val m).comp (R.change.left m) = 0
    rw [he,LinearMap.zero_comp]
  simp [contribution,hw']

include g in
theorem placement : PlacementLaw d := by
  intro a C D i b rapid χ ψ
  obtain ⟨w,hw,hs,he⟩ := output_weight d g a C D i b χ ψ
  refine ⟨w,he,?_⟩
  intro r l c hr
  by_cases hi : (rect d a C D i b).Nonempty
  · by_cases hj : (rect d a C D c.j b).Nonempty
    · let := g.closed.1
      obtain ⟨R⟩ := ProductTransport.Results.horizontal d g a C D i c.j b hi hj
        (tsupport w) (isClosed_tsupport w).isCompact hs 1 1
      obtain ⟨L,hL⟩ := reads_exists d a C D i b c ψ l g
      obtain ⟨Z,ho,hZ⟩ := output_map d g a C D i b r l w hw hs
      exact realize d g a C D i b c ψ (tsupport w) R L Z l r w hL hZ ho hs
        (Subset.refl _) hr
    exact empty_input d a C D i b c ψ l r w hj
  apply built_zero
  intro x hx y p
  have hn : ¬ inside d C D i b x y := fun h => hi ⟨(x,y),⟨hx,trivial⟩,h⟩
  simp [contribution,hn]

end IndexGeometry.GEO12.LiftLocalization.Results.Horizontal

namespace IndexGeometry.GEO12.LiftLocalization.Results

theorem horizontalExpansion : LiftLocalization.Spec.horizontalExpansion := by
  intro _ slices diag sep rect pa d g
  exact Horizontal.assemble_horizontal d (Horizontal.placement d g) slices diag sep rect pa

end IndexGeometry.GEO12.LiftLocalization.Results
