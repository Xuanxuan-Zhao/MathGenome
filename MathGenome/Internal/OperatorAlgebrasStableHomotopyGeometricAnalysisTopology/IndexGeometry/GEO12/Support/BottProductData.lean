import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottProductData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottTrace

noncomputable section
namespace IndexGeometry.GEO12.Support.BottProductData
open LiftBundleGeometry LiftAveraging CompactProduct D01_03
open scoped _root_.Manifold ContDiff Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

variable {K : CompactGroup} {M : Manifold} {E F : SmoothBundle M ℂ}
  {z : BaseAction K M}

def full (E : SmoothBundle M ℂ) : Full E where
  op := LocalCalculus.orderZero E (f := fun _ => 1) contMDiffOn_const
  identity := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    exact one_smul ℂ (s.val x)
  symbol := by
    intro x v
    exact (LocalCalculus.orderZero_symbol E (f := fun _ => 1) contMDiffOn_const x 0 v).trans (one_smul ℂ v)

lemma project_val (D : Full E) (x : M) (v : E.fiber x) :
    (D.bundle.project x v).val = v := D.symbol x v

section
variable (a : LinearAction z E) (D : Full E)

lemma cancel (z : BaseAction K M) (g : K.G) (x : M) : z.act g (z.act g⁻¹ x) = x := by
  rw [← z.mul, mul_inv_cancel, z.one]

def move (g : K.G) (x : M) :
    D.bundle.fiber (z.act g⁻¹ x) →ₗ[ℂ] D.bundle.fiber x :=
  (D.bundle.project x).comp (((a.map g _).trans (reindex E (cancel z g x))).toLinearMap.comp
    (D.bundle.fiber _).subtype)

lemma moved (g : K.G) (x : M) (s : ∀ y, D.bundle.fiber y) :
    (move a D g (z.act g x) (s _)).val = a.map g x (s x).val := by
  change (D.bundle.project _ (reindex E _ (a.map g _ (s _).val))).val = _
  rw [project_val, reindex_apply]
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  have h : z.act g⁻¹ (z.act g x) = x := by rw [← z.mul, inv_mul_cancel, z.one]
  exact (show ∀ y, y = x → HEq (a.map g y (s y).val) (a.map g x (s x).val)
    from by rintro _ rfl; rfl) _ h

def induced :
    letI := base z
    Equivariant.SummandAction (G := K.G) K.G.model D.bundle := by
  letI := base z
  refine ⟨move a D, ?_, ?_, ?_⟩
  · intro s x
    obtain ⟨y,rfl⟩ := onto z 1 x
    apply Subtype.ext
    refine (moved a D 1 y s).trans ?_
    exact eq_of_heq ((a.one y (s y).val).trans (by rw [z.one]; rfl))
  · intro s g h x
    obtain ⟨y,rfl⟩ := onto z (g*h) x
    apply Subtype.ext
    refine Eq.trans ?_ (moved a D (g*h) y s).symm
    apply Eq.symm
    apply eq_of_heq
    refine (a.mul g h y (s y).val).trans ?_
    rw [z.mul]
    have m := moved a D g (z.act h y) (fun x => move a D h x (s _))
    exact (m.trans (congrArg (a.map g (z.act h y)) (moved a D h y s))).symm.heq
  · intro u v w g x hx hy
    let f : K.G × M → K.G × M := fun p => (p.1, z.act p.1⁻¹ p.2)
    have hf : ContMDiff (K.G.model.prod M.model) (K.G.model.prod M.model) ∞ f :=
      contMDiff_fst.prodMk (z.smooth.comp ((K.inv.comp contMDiff_fst).prodMk contMDiff_snd))
    have ho : IsOpen {p : K.G × M | p.2 ∈ E.patch v ∧ z.act p.1 p.2 ∈ E.patch u} :=
      ((E.opened v).preimage continuous_snd).inter ((E.opened u).preimage z.smooth.continuous)
    have hm : f (g,x) ∈ {p : K.G × M | p.2 ∈ E.patch v ∧ z.act p.1 p.2 ∈ E.patch u} :=
      ⟨hy, by change z.act g (z.act g⁻¹ x) ∈ E.patch u; rw [cancel]; exact hx⟩
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    apply (((a.smooth v u w i).contMDiffAt (ho.mem_nhds hm)).comp (g,x) (hf _)).congr_of_eventuallyEq
    filter_upwards with p
    change E.coord u p.2 (D.bundle.project _ (reindex E _ (a.map p.1 _
      (D.bundle.project _ ((E.coord v _).symm w)).val))).val i = _
    rw [project_val, project_val, reindex_coord]
    rfl

theorem induced_law : Induced a D (induced a D) := moved a D
end

lemma traceTransport {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : X ≃ₗ[ℂ] Y) (f : Module.End ℂ X) :
    LinearMap.trace ℂ X f = LinearMap.trace ℂ Y (e.conj f) :=
  (LinearMap.trace_conj' f e).symm

section Reduction
open LinearMap
variable {a : LinearAction z E} {b : LinearAction z F}
  {P : Psi.Action E F} {Q : Psi.Action E E} {t : K.G → ℂ}

def kernelChange (P : Psi.Action E F) (hq : Function.Bijective Q) :
    ker (P.comp Q) ≃ₗ[ℂ] ker P :=
  LinearEquiv.ofBijective
    (Q.restrict (p := ker (P.comp Q)) (q := ker P) (fun _ h => h)) (by
      constructor
      · intro x y h
        exact Subtype.ext (hq.1 (congrArg Subtype.val h))
      · intro x
        obtain ⟨y,hy⟩ := hq.2 x.val
        exact ⟨⟨y, show P (Q y) = 0 by rw [hy]; exact x.property⟩, Subtype.ext hy⟩)

/-- Right composition by an equivariant isomorphism preserves all the
smooth trace tests, including those using an unrelated reverse operator. -/
theorem SmoothTrace.changeOrder (hp : SmoothTrace a b P t) (he : Intertwines a b P)
    (hq : Function.Bijective Q) (hi : Intertwines a a Q) :
    SmoothTrace a b (P.comp Q) t := by
  intro B u v hu hv g
  have hr : range P = range (P.comp Q) := by
    rw [range_comp, range_eq_top.mpr hq.2, Submodule.map_top]
  have hc : CokerAction (G := K) (Translates b) P B v := by
    obtain ⟨e,h⟩ := hv
    exact ⟨(Submodule.quotEquivOfEq _ _ hr).trans e, h⟩
  have hk : KernelAction (B := P) a (actKernel he) :=
    fun k x => translates a k x.val
  have eq : (kernelChange P hq).conj (u g) = actKernel he g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (kernelChange P hq).surjective x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (translate_eq (hi g _ _ (hu g y)))
  rw [← hp B _ v hk hc g, ← eq]
  have hh := traceTransport (X := ↥(ker (P.comp Q))) (Y := ↥(ker P)) (kernelChange P hq) (u g)
  exact congrArg (fun w : ℂ => w - trace ℂ _ (v g)) hh
end Reduction
section OrderOne
open ProductOrderReduction OrderChange ProductFredholm

lemma lengthInvariant {g : RiemannianMetric M} (hg : IsInvariant z g)
    (k : K.G) (x : M) (ξ : Cotangent M x) :
    (cotLength g).size (z.act k x) (pushCov (z := z) k x ξ) = (cotLength g).size x ξ := by
  let η := pushCov (z := z) k x ξ
  let L := (baseEquiv z k).mfderivToContinuousLinearEquiv (by simp) x
  let v := Geometry.sharp g x ξ
  have h : g.g (z.act k x) (L v) = η := by
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := L.surjective w
    exact (hg k x v u).trans ((LinearMap.congr_fun (dual g (Geometry.basis x) ξ) u).trans
      (push_apply (z := z) k x ξ u).symm)
  apply congrArg Real.sqrt
  exact (LinearMap.congr_fun h.symm (Geometry.sharp g _ η)).trans
    ((g.symm _ _ _).trans ((LinearMap.congr_fun (dual g (Geometry.basis _) η) (L v)).trans
      (push_apply (z := z) k x ξ v)))

/-- Keep the actual invariant radius in the result so that dividing out
the order recovers the original boundary without another homotopy. -/
theorem orderOne (hm : Closed M) {a : LinearAction z E} {b : LinearAction z F}
    {P : Psi.Action E F} {σ : Psi.Symbol E F} {t : K.G → ℂ}
    (hp : Psi.PrincipalSymbol 0 P σ) (hs : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ))
    (he : Intertwines a b P) (ht : SmoothTrace a b P t) :
    ∃ (A : Psi.Action E F) (α : Psi.Symbol E F) (N : CotNorm M),
      Psi.PrincipalSymbol 1 A α ∧ (∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ)) ∧
      Intertwines a b A ∧ SmoothTrace a b A t ∧
      (∀ k x ξ, N.size (z.act k x) (pushCov (z := z) k x ξ) = N.size x ξ) ∧
      ∀ x ξ, ξ ≠ 0 → ∀ v, ((N.size x ξ : ℂ)⁻¹) • α x ξ v = σ x ξ v := by
  obtain ⟨g,hg⟩ := invariantMetric hm z
  obtain ⟨ν,h,hi⟩ := invariantPairExists hm a hg
  obtain ⟨Q,hq,eq⟩ := invariantQuantization hm a hg (1/2)
  obtain ⟨R,hr,hsym,er⟩ := equivariantSquare (r := 1) hm g hi hq eq
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hm E
  obtain ⟨J,hj,hb,jr,rj,jj⟩ := correct hm U hr (radialElliptic g hr) hsym
  have ej := equivariantCorrection a er hb jr rj jj
  have hc := LocalCalculus.composition hm hj hp
  rw [zero_add] at hc
  refine ⟨_,_,cotLength g,hc,?_,fun k u v huv => he k _ _ (ej k u v huv),
    ht.changeOrder he hb ej,lengthInvariant hg,?_⟩
  · intro x ξ hn
    apply (hs x ξ hn).comp
    have nz := Complex.ofReal_ne_zero.mpr ((cotLength g).pos x ξ hn).ne'
    simp only [radial,Real.rpow_one]
    exact (LinearEquiv.smulOfNeZero ℂ (E.fiber x) _ nz).bijective
  · intro x ξ hn v
    have nz := Complex.ofReal_ne_zero.mpr ((cotLength g).pos x ξ hn).ne'
    simp only [LinearMap.comp_apply,radial,Real.rpow_one,LinearMap.smul_apply,
      LinearMap.id_apply,map_smul]
    exact inv_smul_smul₀ nz _
end OrderOne
section Comparison
open LinearMap
lemma traceIntertwined {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : X ≃ₗ[ℂ] Y) (f : Module.End ℂ X) (g : Module.End ℂ Y)
    (h : ∀ x, e (f x) = g (e x)) : trace ℂ _ f = trace ℂ _ g := by
  have eq : e.conj f = g := by
    apply LinearMap.ext
    intro y
    change e (f (e.symm y)) = g y
    rw [h,e.apply_symm_apply]
  exact (traceTransport e f).trans (congrArg (trace ℂ _) eq)

theorem smoothTraceOfRegular {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {P : Psi.Action E F} {A : H →L[ℂ] L} (R : Equivariant.RegularModel K.G P A)
    {a : LinearAction z E} {b : LinearAction z F}
    (ha : ∀ g s, Translates a g s (R.src g s)) (hb : ∀ g s, Translates b g s (R.dst g s)) :
    SmoothTrace a b P (char (Equivariant.index R.A R.B A R.fred R.inter)) := by
  intro B u v hu hv g
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := Equivariant.smoothComparison R
  obtain ⟨e,he⟩ := hv
  refine Eq.trans ?_ (Equivariant.character _ _ _ R.fred R.inter g).symm
  apply congrArg₂ (· - ·)
  · refine traceIntertwined (X := ↥(ker P)) (Y := ↥A.ker) i (u g) (Equivariant.kernelRep R.inter g) ?_
    intro x
    refine Eq.trans ?_ (hi g x)
    exact congrArg i (Subtype.ext ((translate_eq (hu g x)).trans
      (translate_eq (ha g x.val)).symm))
  · apply Eq.trans (b := trace ℂ _ (R.onCoker g))
    · symm
      refine traceIntertwined (X := ↥F.sections ⧸ range P) (Y := ↥(ker B)) e (R.onCoker g) (v g) ?_
      intro x
      obtain ⟨y,rfl⟩ := (range P).mkQ_surjective x
      exact he g _ _ (hb g y)
    · exact traceIntertwined (X := ↥F.sections ⧸ range P) (Y := ↥A.adjoint.ker) j (R.onCoker g) (Equivariant.kernelRep R.inter.adjoint g) (hj g)
end Comparison

section ChangeCore
variable {G X Y U W H L : Type} [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {P : X →ₗ[ℂ] Y} {A : H →L[ℂ] L}

def changeCore (R : Equivariant.RegularModel G P A) (e : U ≃ₗ[ℂ] X) (f : W ≃ₗ[ℂ] Y) :
    Equivariant.RegularModel G (f.symm.toLinearMap.comp (P.comp e.toLinearMap)) A where
  src := (e.symm.conjRingEquiv.toMonoidHom).comp R.src
  dst := (f.symm.conjRingEquiv.toMonoidHom).comp R.dst
  A := R.A
  B := R.B
  i := R.i.comp e.toLinearMap
  j := R.j.comp f.toLinearMap
  injI := R.injI.comp e.injective
  injJ := R.injJ.comp f.injective
  denseI := by
    change DenseRange (R.i ∘ e)
    rw [DenseRange,Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact R.denseI
  denseJ := by
    change DenseRange (R.j ∘ f)
    rw [DenseRange,Set.range_comp, f.surjective.range_eq, Set.image_univ]
    exact R.denseJ
  equivI := by
    intro g x
    change R.i (e (e.symm (R.src g (e x)))) = _
    rw [e.apply_symm_apply]
    exact R.equivI _ _
  equivJ := by
    intro g x
    change R.j (f (f.symm (R.dst g (f x)))) = _
    rw [f.apply_symm_apply]
    exact R.equivJ _ _
  extend := by
    intro x
    change A (R.i (e x)) = R.j (f (f.symm (P (e x))))
    rw [f.apply_symm_apply,R.extend]
  fred := R.fred
  inter := R.inter
  regular := by
    rintro x ⟨y,hy⟩
    obtain ⟨w,hw⟩ := R.regular x ⟨f y,hy⟩
    exact ⟨e.symm w,(congrArg R.i (e.apply_symm_apply w)).trans hw⟩
end ChangeCore

def sectionEquiv (D : Full E) : E.sections ≃ₗ[ℂ] D.bundle.sections where
  __ := D.bundle.proj
  invFun := Subtype.val
  left_inv s := show D.op.act s = s by rw [D.identity]; rfl
  right_inv s := Subtype.ext (show D.op.act s.val = s.val by rw [D.identity]; rfl)

lemma sectionTranslation (D : Full E) (a : LinearAction z E) :
    letI := base z
    ∀ (c : Equivariant.SummandAction (G := K.G) K.G.model D.bundle), Induced a D c →
      ∀ ρ, Equivariant.Translates c ρ → ∀ g s,
        Translates a g s ((sectionEquiv D).symm (ρ g (sectionEquiv D s))) := by
  letI := base z
  intro c hc ρ hρ g s x
  change (ρ g (sectionEquiv D s)).val.val (z.act g x) = _
  rw [hρ]
  have h := hc g x (fun y => D.bundle.project y ((sectionEquiv D s).val.val y))
  have hx : (sectionEquiv D s).val = s := (sectionEquiv D).symm_apply_apply s
  exact h.trans (congrArg (a.map g x) ((project_val D x _).trans
    (congrArg (fun v : E.sections => v.val x) hx)))


section Realization
open Equivariant.Relative Psi.Summand

def fiberEquiv (D : Full E) (x : M) : E.fiber x ≃ₗ[ℂ] D.bundle.fiber x where
  __ := D.bundle.project x
  invFun := Subtype.val
  left_inv := project_val D x
  right_inv v := Subtype.ext (project_val D x v.val)

lemma closedRealization (hm : Closed M) (D : Full E) (T : Full F)
    (a : LinearAction z E) (b : LinearAction z F) :
    letI := base z
    letI := regular z
    ∀ (c : Equivariant.SummandAction (G := K.G) K.G.model D.bundle)
      (d : Equivariant.SummandAction (G := K.G) K.G.model T.bundle),
    Induced a D c → Induced b T d →
    ∀ (q : Seam c d) (k : K.G → ℂ → ℤ), ClosedValue q k →
    ∃ (w : Seam c d) (A : Psi.Action E F) (α : Psi.Symbol E F) (N : CotNorm M),
      Path q w ∧ w.K = Set.univ ∧
      Psi.PrincipalSymbol 1 A α ∧ (∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ)) ∧
      Intertwines a b A ∧ SmoothTrace a b A (char k) ∧
      (∀ g x ξ, N.size (z.act g x) (pushCov (z := z) g x ξ) = N.size x ξ) ∧
      ∀ x ξ, ξ ≠ 0 → ∀ v, (w.s 1 x ξ v).val = ((N.size x ξ : ℂ)⁻¹) • α x ξ v.val := by
  letI := base z
  letI := regular z
  let : ContMDiffMul K.G.model ∞ K.G := ⟨K.mul⟩
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  let := hm.1
  intro c d hc hd q k hk
  obtain ⟨δ,ν,models⟩ := Equivariant.invariantModels (G := K.G) K.G.model hm
  obtain ⟨X⟩ := models D.bundle c
  obtain ⟨Y⟩ := models T.bundle d
  obtain ⟨r,hr,l,hl,_⟩ := classicalIndex hm hk X Y
  let P : Psi.Action E F := extendOp l.P
  let R : Equivariant.RegularModel K.G P l.A :=
    changeCore l.model (sectionEquiv D) (sectionEquiv T)
  have ha : ∀ g s, Translates a g s (R.src g s) :=
    sectionTranslation D a c hc l.model.src (l.src.symm ▸ X.translates)
  have hb : ∀ g s, Translates b g s (R.dst g s) :=
    sectionTranslation T b d hd l.model.dst (l.dst.symm ▸ Y.translates)
  have he : Intertwines a b P := by
    intro g s t ht
    rw [(translate_eq ht).trans (translate_eq (ha g s)).symm, R.commutes]
    exact hb _ _
  have ht : SmoothTrace a b P (char k) := by
    rw [← hl]
    exact smoothTraceOfRegular R ha hb
  have hs : ∀ x ξ, ξ ≠ 0 → Function.Bijective (extendSym (r.s 1) x ξ) := fun x ξ hn =>
    (fiberEquiv T x).symm.bijective.comp ((r.boundaryInvertible x ξ hn).comp
      (fiberEquiv D x).bijective)
  obtain ⟨A,α,N,hp,hi,ha',ht',hn,hv⟩ := orderOne hm l.principal hs he ht
  obtain ⟨w,hw,hwk,hws⟩ := r.enlarge isCompact_univ (fun _ _ _ => trivial) (Set.subset_univ _)
  refine ⟨w,A,α,N,hr.trans hw,hwk,hp,hi,ha',ht',hn,?_⟩
  intro x ξ h v
  rw [hws]
  refine Eq.trans ?_ (hv x ξ h v.val).symm
  exact congrArg (fun u => (r.s 1 x ξ u).val) ((fiberEquiv D x).apply_symm_apply v).symm
end Realization

open Equivariant.Relative

/-- Recompute the character on any full-bundle extension, using uniqueness
to compare it with the input value. No agreement of the compactifications
or of their Hilbert realizations is needed. -/
theorem factorOfExtension {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {j : K.G →* (V ≃ₗᵢ[ℝ] V)} {t : K.G → ℂ}
    (mat : MatrixGroup K) (sj : SmoothOrth (K := K) j) (ht : BottTrace K j t)
    {r : ℕ} {e : OrthonormalBasis (Fin r) ℝ V}
    {U : Manifold} [MulAction K.G U] [ContMDiffSMul K.G.model U.model ∞ K.G U]
    {S R : Psi.Summand U} {u : Equivariant.SummandAction (G := K.G) K.G.model S}
    {v : Equivariant.SummandAction (G := K.G) K.G.model R} {p s : Seam u v}
    (model : traceModel e (K := K) j p) (path : Path p s)
    (hm : Closed M) (i : D01_02.Inclusion U M)
    (D : Full E) (T : Full F) (a : LinearAction z E) (b : LinearAction z F) :
    letI := base z
    letI := regular z
    (∀ (g : K.G) x, i.f (g • x) = g • i.f x) →
    ∀ (c : Equivariant.SummandAction (G := K.G) K.G.model D.bundle)
      (d : Equivariant.SummandAction (G := K.G) K.G.model T.bundle),
    Induced a D c → Induced b T d → ∀ q : Seam c d, Nonempty (Extension i s q) →
    ∃ (A : Psi.Action E F) (α : Psi.Symbol E F),
      Psi.PrincipalSymbol 1 A α ∧ (∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ)) ∧
      Intertwines a b A ∧ Factor a b A α j t := by
  letI := base z
  letI := regular z
  let : ContMDiffMul K.G.model ∞ K.G := ⟨K.mul⟩
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  intro hi c d hc hd q hq
  obtain ⟨k,hk,_⟩ := closedValue hm q
  have hnew : BottTrace K j (char k) :=
    ⟨r,e,U,_,_,S,R,u,v,p,model,k,⟨s,path,M,base z,regular z,hm,i,hi,
      D.bundle,T.bundle,c,d,q,hq,hk⟩,fun _ => rfl⟩
  have eq := BottTrace.trace_unique mat sj ht hnew
  obtain ⟨w,A,α,N,hw,hwk,hp,hi',ha,ht',hn,hv⟩ := closedRealization hm D T a b c d hc hd q k hk
  rw [eq]
  exact ⟨A,α,hp,hi',ha,ht',D,T,c,d,hc,hd,r,e,U,_,_,S,R,u,v,p,s,model,path,i,hi,
    q,w,N,hq,hw,hwk,hn,hv⟩


section Product
variable (G : CompactGroup) (X Y : Manifold)

def principal [Subsingleton G.G] : Principal G X where
  Q := X
  π := id
  smooth := contMDiff_id
  right q _ := q
  one _ := rfl
  mul _ _ _ := rfl
  invariant _ _ := rfl
  regular := contMDiff_fst
  n := 1
  U _ := Set.univ
  opened _ := isOpen_univ
  sec _ := id
  gauge _ _ := 1
  secSmooth _ := contMDiff_id.contMDiffOn
  gaugeSmooth _ := contMDiffOn_const
  proj _ _ _ := rfl
  trivial _ _ _ := rfl
  unique _ _ _ _ := Subsingleton.elim _ _
  φ _ _ := 1
  scalar _ := contMDiffOn_const
  supp _ := Set.subset_univ _
  squares _ := by simp

def trivialBase : BaseAction G Y where
  act _ := id
  one _ := rfl
  mul _ _ _ := rfl
  smooth := contMDiff_snd

def trivialLinear (B : SmoothBundle Y ℂ) : LinearAction (trivialBase G Y) B where
  map _ _ := LinearEquiv.refl _ _
  one _ _ := HEq.rfl
  mul _ _ _ _ := HEq.rfl
  smooth u v w j := (B.transition v u w j).comp contMDiff_snd.contMDiffOn
    (fun _ h => ⟨h.2,h.1⟩)

def associated [Subsingleton G.G] (dim : M.dim = X.dim + Y.dim)
    (e : (X × Y) ≃ₘ^∞⟮X.model.prod Y.model,M.model⟯ M) :
    Associated (principal G X) (trivialBase G Y) M where
  dim := dim
  pair x y := e (x,y)
  smooth := e.contMDiff
  orbit _ _ _ := rfl
  inj _ _ _ h := congrArg Prod.snd (e.injective h)
  base m := (e.symm m).1
  proj q y := congrArg Prod.fst (e.symm_apply_apply (q,y))
  baseSmooth := e.symm.contMDiff.fst
  rep := e.symm
  onto := e.apply_symm_apply
  descend := by
    intro U _ f hf
    have h : ContMDiffOn (X.model.prod Y.model) Y.model ∞ (f ∘ e) (e ⁻¹' U) := hf
    exact (h.comp e.symm.contMDiff.contMDiffOn
      (fun m hm => show e (e.symm m) ∈ U by rw [e.apply_symm_apply]; exact hm)).congr
        (fun m _ => congrArg f (e.apply_symm_apply m).symm)

variable {X Y}

structure Input (K : CompactGroup) (X : Manifold) where
  closed : Closed X
  action : BaseAction K X
  src : SmoothBundle X ℂ
  dst : SmoothBundle X ℂ
  u : LinearAction action src
  v : LinearAction action dst
  op : Psi.Action src dst
  symbol : Psi.Symbol src dst
  principalSymbol : Psi.PrincipalSymbol 1 op symbol
  elliptic : ∀ x ξ, ξ ≠ 0 → Function.Bijective (symbol x ξ)
  equivariant : Intertwines u v op

def data [Subsingleton G.G] (A : Input K X) (B : Input K Y)
    (dim : M.dim = X.dim + Y.dim)
    (e : (X × Y) ≃ₘ^∞⟮X.model.prod Y.model,M.model⟯ M) : BundleData where
  K := G
  X := X
  F := Y
  M := M
  hX := A.closed
  hF := B.closed
  P := principal G X
  r := trivialBase G Y
  Z := associated G X Y dim e
  E := A.src
  E' := A.dst
  V := B.src
  V' := B.dst
  L := trivialLinear G Y B.src
  R := trivialLinear G Y B.dst
  D := CornerCoefficient.coefficient (associated G X Y dim e) A.src (trivialLinear G Y B.src)
  H := CornerCoefficient.coefficient (associated G X Y dim e) A.dst (trivialLinear G Y B.src)
  W := CornerCoefficient.coefficient (associated G X Y dim e) A.src (trivialLinear G Y B.dst)
  A := A.op
  B := B.op
  α := A.symbol
  β := B.symbol
  pa := A.principalSymbol
  pb := B.principalSymbol
  ea := A.elliptic
  eb := B.elliptic
  equiv := by
    intro g s t h
    have ht : t = s := Subtype.ext (funext h)
    subst t
    intro y
    rfl
end Product

namespace Point
open SmoothManifolds
abbrev Space := ModelSpace 0 .euclidean

def origin : Space := ⟨0,Set.mem_univ _⟩

def model : ModelWithCorners ℝ (Euclidean 0) Space :=
  ModelWithCorners.ofTargetUniv ℝ
    (show Space ≃ Euclidean 0 from
      ⟨Subtype.val, fun x => ⟨x,Set.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩).toPartialEquiv
    rfl rfl continuous_subtype_val (continuous_id.subtype_mk _)

def presentation : SmoothManifolds.SmoothManifold 0 .euclidean Space where
  topologicalManifold := ⟨inferInstance,inferInstance,Set.univ,fun x =>
    ⟨OpenPartialHomeomorph.refl _,Set.mem_univ _,Set.mem_univ _⟩⟩
  smoothStructure := by
    have h (f : Space → Space) (s : Set Space) : AtlasData.ContDiffOnModel ⊤ f s := by
      intro x _
      exact ⟨Set.univ,isOpen_univ,trivial,fun _ => 0,contDiffOn_const,
        fun _ _ _ => Subsingleton.elim _ _⟩
    exact ⟨Set.univ,⟨fun x => ⟨OpenPartialHomeomorph.refl _,trivial,trivial⟩,
      fun _ _ _ _ => ⟨h _ _,h _ _⟩⟩,fun _ _ hsub => Set.eq_univ_of_univ_subset hsub⟩

def point : Manifold where
  dim := 0
  kind := .euclidean
  carrier := Space
  presentation := Point.presentation
  model := Point.model
  inclusion _ := rfl
  compatible := Set.subset_univ _

def singleton : CompactGroup := by
  let : Subsingleton point := inferInstanceAs (Subsingleton Space)
  let : Group point := {
    one := origin
    mul := fun _ _ => origin
    inv := fun _ => origin
    mul_assoc := fun _ _ _ => rfl
    one_mul := fun _ => Subsingleton.elim _ _
    mul_one := fun _ => Subsingleton.elim _ _
    inv_mul_cancel := fun _ => rfl }
  exact { G := point
          compact := inferInstance
          topGroup := { continuous_mul := continuous_const (y := (origin : point))
                        continuous_inv := continuous_const (y := (origin : point)) }
          mul := contMDiff_const (c := (1 : point))
          inv := contMDiff_const (c := (1 : point)) }

instance : Subsingleton singleton.G := inferInstanceAs (Subsingleton Space)
end Point


section Diagonal
variable {X Y : Manifold} (a : BaseAction K X) (b : BaseAction K Y)
  (e : (X × Y) ≃ₘ^∞⟮X.model.prod Y.model,M.model⟯ M)

def diagonal : BaseAction K M where
  act g m := e (a.act g (e.symm m).1,b.act g (e.symm m).2)
  one m := by rw [a.one,b.one,Prod.mk.eta,e.apply_symm_apply]
  mul g h m := by rw [a.mul,b.mul,e.symm_apply_apply]
  smooth := by
    have hs : ContMDiff (K.G.model.prod M.model) (X.model.prod Y.model) ∞
        (fun p : K.G × M => e.symm p.2) := e.symm.contMDiff.comp contMDiff_snd
    exact e.contMDiff.comp ((a.smooth.comp (contMDiff_fst.prodMk hs.fst)).prodMk
      (b.smooth.comp (contMDiff_fst.prodMk hs.snd)))

lemma diagonal_pair (g : K.G) (x : X) (y : Y) :
    (diagonal a b e).act g (e (x,y)) = e (a.act g x,b.act g y) := by
  change e (a.act g (e.symm (e (x,y))).1,b.act g (e.symm (e (x,y))).2) = _
  rw [e.symm_apply_apply]
end Diagonal


namespace Tensor
open CornerCoefficient
variable {X Y : Manifold} {x : BaseAction K X} {y : BaseAction K Y}
  {U : SmoothBundle X ℂ} {V : SmoothBundle Y ℂ}
  (a : LinearAction x U) (b : LinearAction y V)

def matrix (g : K.G) (u : X) := actFrame a u (x.act g u) g u

lemma self_eq {u v : X} (h : u = v) {w : U.fiber u} {t : U.fiber v}
    (hw : HEq w t) : U.coord u u w = U.coord v v t := by
  subst v
  rw [eq_of_heq hw]

lemma matrix_one (u : X) : matrix a 1 u = LinearEquiv.refl _ _ := by
  apply LinearEquiv.ext
  intro t
  exact (self_eq (x.one u) (a.one u ((U.coord u u).symm t))).trans
    ((U.coord u u).apply_symm_apply t)

lemma matrix_mul (g h : K.G) (u : X) :
    matrix a (g*h) u = (matrix a h u).trans (matrix a g (x.act h u)) := by
  apply LinearEquiv.ext
  intro t
  simp only [matrix,actFrame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact self_eq (x.mul g h u) (a.mul g h u _)

lemma inFrames (l r : X) (g : K.G) (u : X) :
    (((change U u l u).symm.trans (matrix a g u)).trans
      (change U (x.act g u) r (x.act g u))) = actFrame a l r g u := by
  apply LinearEquiv.ext
  intro t
  simp [matrix,change,actFrame]

variable (dim : M.dim = X.dim + Y.dim)
    (e : (X × Y) ≃ₘ^∞⟮X.model.prod Y.model,M.model⟯ M)

def coeff (U : SmoothBundle X ℂ) (V : SmoothBundle Y ℂ) :=
  coefficient (associated Point.singleton X Y dim e) U (trivialLinear Point.singleton Y V)

def mat (g : K.G) (m : M) := both (matrix a g (e.symm m).1) (matrix b g (e.symm m).2)

lemma mat_one (m : M) (w : Mat U.rank V.rank) : mat a b e 1 m w = w := by
  rw [mat,matrix_one,matrix_one]
  rfl

lemma mat_mul (g h : K.G) (m : M) (w : Mat U.rank V.rank) :
    mat a b e (g*h) m w = mat a b e g ((diagonal x y e).act h m) (mat a b e h m w) := by
  simp only [mat,diagonal,e.symm_apply_apply,compose,matrix_mul]

def frames (U : SmoothBundle X ℂ) (V : SmoothBundle Y ℂ) (l m : M) :=
  both (change U (e.symm m).1 (e.symm l).1 (e.symm m).1)
    (change V (e.symm m).2 (e.symm l).2 (e.symm m).2)

lemma mat_coord (l r : M) (g : K.G) (m : M) (w : Mat U.rank V.rank) :
    frames e U V r ((diagonal x y e).act g m)
      (mat a b e g m ((frames e U V l m).symm w)) =
    both (actFrame a (e.symm l).1 (e.symm r).1 g (e.symm m).1)
      (actFrame b (e.symm l).2 (e.symm r).2 g (e.symm m).2) w := by
  simp only [frames,mat,diagonal,e.symm_apply_apply,both_inv,compose,inFrames]

lemma mat_smooth (l r : M) (w : Vec (U.rank * V.rank)) (i : Fin (U.rank * V.rank)) :
    ContMDiffOn (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun p : K.G × M => (coeff dim e U V).total.coord r ((diagonal x y e).act p.1 p.2)
        (mat a b e p.1 p.2 (((coeff dim e U V).total.coord l p.2).symm w)) i)
      {p | p.2 ∈ (coeff dim e U V).total.patch l ∧
          (diagonal x y e).act p.1 p.2 ∈ (coeff dim e U V).total.patch r} := by
  let S := {p : K.G × M | p.2 ∈ (coeff dim e U V).total.patch l ∧
          (diagonal x y e).act p.1 p.2 ∈ (coeff dim e U V).total.patch r}
  let A := fun p : K.G × M => actFrame a (e.symm l).1 (e.symm r).1 p.1 (e.symm p.2).1
  let B := fun p : K.G × M => actFrame b (e.symm l).2 (e.symm r).2 p.1 (e.symm p.2).2
  have hs : ContMDiff (K.G.model.prod M.model) (X.model.prod Y.model) ∞
      (fun p : K.G × M => e.symm p.2) := e.symm.contMDiff.comp contMDiff_snd
  have ha (v j) : ContMDiffOn (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞ (fun p => A p v j) S := by
    refine (a.smooth _ _ v j).comp (contMDiff_fst.prodMk hs.fst).contMDiffOn ?_
    intro p hp
    refine ⟨hp.1.2,?_⟩
    have h : (e.symm ((diagonal x y e).act p.1 p.2)).1 ∈ U.patch (e.symm r).1 := hp.2.2
    simp only [diagonal,e.symm_apply_apply] at h
    exact h
  have hb (v j) : ContMDiffOn (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞ (fun p => B p v j) S := by
    refine (b.smooth _ _ v j).comp (contMDiff_fst.prodMk hs.snd).contMDiffOn ?_
    intro p hp
    refine ⟨hp.1.1.2,?_⟩
    have h : (e.symm ((diagonal x y e).act p.1 p.2)).2 ∈ V.patch (e.symm r).2 := hp.2.1.2
    simp only [diagonal,e.symm_apply_apply] at h
    exact h
  let u : Mat U.rank V.rank := flat.symm w
  let k := finProdFinEquiv.symm i
  let : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ :=
    ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
      (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩
  refine ContMDiffOn.congr (f := fun p => ∑ j, A p (fun t => u t j) k.1 *
    B p (Pi.single j 1) k.2) (contMDiffOn_finsetSum fun j _ => (ha _ _).mul (hb _ _)) ?_
  intro p _
  change frames e U V r ((diagonal x y e).act p.1 p.2)
    (mat a b e p.1 p.2 ((frames e U V l p.2).symm u)) k.1 k.2 = _
  rw [mat_coord]
  exact expand (B p) (left (A p) u k.1) k.2

def tensorLinear : LinearAction (diagonal x y e) (coeff dim e U V).total where
  map := mat a b e
  one m v := (mat_one a b e m v).heq
  mul g h m v := (mat_mul a b e g h m v).heq
  smooth := mat_smooth a b dim e

def outer {n m : ℕ} (s : Vec n) (t : Vec m) : Mat n m :=
  fun i j => s i * t j

lemma both_outer {n m : ℕ} (A : Auto n) (B : Auto m) (s : Vec n) (t : Vec m) :
    both A B (outer s t) = outer (A s) (B t) := by
  funext i
  have hl : left A (outer s t) i = A s i • t := by
    funext j
    change A (fun k => s k * t j) i = A s i * t j
    rw [show (fun k => s k * t j) = t j • s by funext k; exact mul_comm _ _]
    exact (congrFun (map_smul A (t j) s) i).trans (mul_comm _ _)
  change B (left A (outer s t) i) = A s i • B t
  rw [hl,map_smul]

lemma pure_iff (l : X) (r : Y) (w : Mat U.rank V.rank) (u : U.fiber l) (v : V.fiber r) :
    LiftBundleGeometry.Pure (coeff dim e U V) (0 : Fin 1) l (Set.mem_univ _) r w u v ↔
      w = outer (U.coord l l u) (V.coord r r v) := by
  have col (t : Y) (j : Fin V.rank) :
      (coeff dim e U V).col (0 : Fin 1) l (Set.mem_univ _) r t w j =
      (U.coord l l).symm (fun i => V.coord t r ((V.coord r r).symm (w i)) j) := rfl
  constructor
  · intro h
    funext i j
    have h' := h r j
    rw [col] at h'
    have h'' := congrArg (U.coord l l) h'
    rw [LinearEquiv.apply_symm_apply,map_smul] at h''
    have hh := congrFun h'' i
    simp only [LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul] at hh
    exact hh.trans (mul_comm _ _)
  · intro hw t j
    rw [col]
    apply (U.coord l l).injective
    rw [LinearEquiv.apply_symm_apply,map_smul,hw]
    funext i
    change V.coord t r ((V.coord r r).symm (U.coord l l u i • V.coord r r v)) j = _
    rw [map_smul,LinearEquiv.symm_apply_apply,map_smul]
    exact mul_comm _ _

lemma tensorLaw : TensorAction (coeff dim e U V) (0 : Fin 1) rfl a b (tensorLinear a b dim e)
    (diagonal_pair x y e) := by
  intro g l r w u v hw
  have h := (pure_iff dim e l r w u v).mp hw
  apply (pure_iff dim e _ _ _ _ _).mpr
  have cast_eq (i j : M) (hij : i = j) (t : (coeff dim e U V).total.fiber i) :
      (hij ▸ t : (coeff dim e U V).total.fiber j) = (t : Mat U.rank V.rank) := by
    subst j
    rfl
  refine (cast_eq _ _ (diagonal_pair x y e g l r) _).trans ?_
  change mat a b e g (e (l,r)) w = _
  rw [h,mat,e.symm_apply_apply,both_outer]
  simp [matrix,actFrame]
end Tensor

def productAction {X Y : Manifold} (A : Input K X) (B : Input K Y)
    (dim : M.dim = X.dim + Y.dim)
    (e : (X × Y) ≃ₘ^∞⟮X.model.prod Y.model,M.model⟯ M) :
    ProductAction (data Point.singleton A B dim e) where
  group := K
  i := (0 : Fin 1)
  globalChart := rfl
  unit _ := rfl
  x := A.action
  y := B.action
  z := diagonal A.action B.action e
  product := diagonal_pair A.action B.action e
  e := A.u
  e' := A.v
  f := B.u
  f' := B.v
  eqA := A.equivariant
  eqB := B.equivariant
  src := Tensor.tensorLinear A.u B.u dim e
  hor := Tensor.tensorLinear A.v B.u dim e
  ver := Tensor.tensorLinear A.u B.v dim e
  srcLaw := Tensor.tensorLaw A.u B.u dim e
  horLaw := Tensor.tensorLaw A.v B.u dim e
  verLaw := Tensor.tensorLaw A.u B.v dim e


namespace Rechart
open SmoothManifolds Set
variable {L H W : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
  {I : ModelWithCorners ℝ L H} [IsManifold I ∞ W]
  {n : ℕ} (e : L ≃L[ℝ] Euclidean n) (h : I.boundary W = ∅)

def model (n : ℕ) : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  ModelWithCorners.ofTargetUniv ℝ
    (show ModelSpace n .euclidean ≃ Euclidean n from
      ⟨Subtype.val, fun x => ⟨x,Set.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩).toPartialEquiv
    rfl rfl continuous_subtype_val (continuous_id.subtype_mk _)

def homeo : L ≃ₜ ModelSpace n .euclidean where
  toFun x := ⟨e x,mem_univ _⟩
  invFun x := e.symm x.val
  left_inv := e.symm_apply_apply
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  continuous_toFun := e.continuous.subtype_mk _
  continuous_invFun := e.symm.continuous.comp continuous_subtype_val

include h in
lemma targetOpen (x : W) : IsOpen (extChartAt I x).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  let y := (extChartAt I x).symm v
  have hy : y ∈ I.interior W := by
    have he := I.interior_union_boundary_eq_univ (M := W)
    rw [h,union_empty] at he
    rw [he]
    trivial
  have hm : y ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target hv
  have hi : extChartAt I x y ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H x) hm).mp hy
  rw [show extChartAt I x y = v from (extChartAt I x).right_inv hv] at hi
  exact mem_interior_iff_mem_nhds.mp hi

def opened (x : W) : OpenPartialHomeomorph W L where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := targetOpen h x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

def coord (x : W) : ModelChart n .euclidean W :=
  (opened h x).trans (homeo e).toOpenPartialHomeomorph

def charts : ChartedSpace (ModelSpace n .euclidean) W where
  atlas := range (coord e h)
  chartAt := coord e h
  mem_chart_source x := ⟨mem_extChartAt_source x,trivial⟩
  chart_mem_atlas x := ⟨x,rfl⟩

lemma transition (x y : W) :
    ContDiffOn ℝ ∞ (fun v => e (extChartAt I y ((extChartAt I x).symm (e.symm v))))
      ((model n).symm ⁻¹' ((coord e h x).symm.trans (coord e h y)).source) := by
  apply e.contDiff.comp_contDiffOn
  refine (contDiffOn_ext_coord_change (I := I) (n := ∞) y x).comp
    e.symm.contDiff.contDiffOn ?_
  exact fun _ hv => ⟨hv.1.2,hv.2.1⟩

lemma compatible (x y : W) : AtlasData.ContDiffOnModel ⊤
    ((coord e h x).symm.trans (coord e h y))
    ((coord e h x).symm.trans (coord e h y)).source := by
  intro v hv
  exact ⟨_,((coord e h x).symm.trans (coord e h y)).open_source.preimage
    (model n).continuous_symm,hv,_,transition e h x y,fun _ _ _ => rfl⟩

lemma atlasSmooth : IsContDiffAtlas ⊤ (range (coord e h)) := by
  refine ⟨fun x => ⟨_,⟨x,rfl⟩,mem_extChartAt_source x,trivial⟩,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨compatible e h x y,compatible e h y x⟩

lemma smooth :
    letI := charts e h
    IsManifold (model n) ∞ W := by
  letI := charts e h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact (transition e h x y).mono inter_subset_left

variable [T2Space W] [SecondCountableTopology W]

def bundled : Manifold :=
  letI := charts e h
  let A := atlasSmooth e h
  { dim := n
    kind := .euclidean
    carrier := W
    presentation := ⟨⟨inferInstance,inferInstance,_,A.1⟩,⟨_,maximalExtension_isMaximal A⟩⟩
    model := model n
    inclusion := fun _ => rfl
    charts := charts e h
    compatible := subset_maximalExtension A
    regular := smooth e h }

def identify : W ≃ₘ^∞⟮I,(bundled e h).model⟯ (bundled e h) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    refine contMDiff_iff.mpr ⟨continuous_id,fun x y => ?_⟩
    exact e.contDiff.comp_contDiffOn
      ((contDiffOn_ext_coord_change (I := I) (n := ∞) (show W from y) x).mono
        fun _ hv => ⟨hv.1,hv.2.1.1⟩)
  contMDiff_invFun := by
    refine contMDiff_iff.mpr ⟨continuous_id,fun x y => ?_⟩
    exact (contDiffOn_ext_coord_change (I := I) (n := ∞) y (show W from x)).comp
      e.symm.contDiff.contDiffOn (fun _ hv => ⟨hv.1.2.2,hv.2⟩)
end Rechart


lemma productManifold {X Y : Manifold} (hx : Closed X) (hy : Closed Y) :
    ∃ M : Manifold, M.dim = X.dim + Y.dim ∧
      Nonempty ((X × Y) ≃ₘ^∞⟮X.model.prod Y.model,M.model⟯ M) := by
  have h : (X.model.prod Y.model).boundary (X × Y) = ∅ := by
    rw [ModelWithCorners.boundary_prod,hx.2,hy.2]
    apply Set.eq_empty_of_forall_notMem
    rintro p (h | h)
    · exact h.2
    · exact h.1
  let e : (Model X × Model Y) ≃L[ℝ] SmoothManifolds.ModelData.Euclidean (X.dim+Y.dim) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) _ _ (by
      rw [Module.finrank_prod]
      simp [Model,SmoothManifolds.ModelData.Euclidean])).toContinuousLinearEquiv
  exact ⟨Rechart.bundled e h,rfl,⟨Rechart.identify e h⟩⟩

def Realized {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (K : CompactGroup) (j : K.G →* (V ≃ₗᵢ[ℝ] V)) (t : K.G → ℂ) :=
  ∃ (X : Manifold) (A : Input K X), Factor A.u A.v A.op A.symbol j t

theorem assemble (realize : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {K : CompactGroup} {j : K.G →* (V ≃ₗᵢ[ℝ] V)} {t : K.G → ℂ},
    MatrixGroup K → 0 < Module.finrank ℝ V → SmoothOrth (K := K) j →
    BottTrace K j t → Realized K j t) : Spec.productData := by
  intro V W _ _ _ _ _ _ K j l t s mat hv hw sj sl ht hs
  obtain ⟨X,A,ha⟩ := realize mat hv sj ht
  obtain ⟨Y,B,hb⟩ := realize mat hw sl hs
  obtain ⟨M,dim,⟨e⟩⟩ := productManifold A.closed B.closed
  exact ⟨data Point.singleton A B dim e, inferInstanceAs (Subsingleton Point.singleton.G),
    productAction A B dim e,rfl,rfl,ha,hb⟩

section Clutch
open Equivariant.Relative.Neighborhood
variable {U : Manifold} [MulAction K.G U] [ContMDiffSMul K.G.model U.model ∞ K.G U]
    {D T : Psi.Summand U} {a : Equivariant.SummandAction (G := K.G) K.G.model D}
    {b : Equivariant.SummandAction (G := K.G) K.G.model T}

def ReplaceImages : Prop :=
  ∀ {K : CompactGroup} {U M : Manifold} [MulAction K.G U]
    [ContMDiffSMul K.G.model U.model ∞ K.G U] {D T : Psi.Summand U}
    {a : Equivariant.SummandAction (G := K.G) K.G.model D}
    {b : Equivariant.SummandAction (G := K.G) K.G.model T}
    (s : Seam a b) (i : D01_02.Inclusion U M) (z : BaseAction K M),
    letI := base z
    letI := regular z
    Closed M → (∀ (g : K.G) x, i.f (g • x) = g • i.f x) →
    ∀ (m n : ℕ) (S : ImageData K.G.model K.G M ((Fin m → ℂ) × (Fin n → ℂ)))
      (R : ImageData K.G.model K.G M (Fin n → ℂ)) (q : Seam S.action R.action),
      (∀ x v, R.P x v = v) →
      (∀ x, Nonempty (S.bundle.fiber x ≃ₗ[ℂ] (Fin n → ℂ))) →
      Nonempty (Extension i s q) →
      ∃ (E F : SmoothBundle M ℂ) (B : Full E) (C : Full F)
        (u : LinearAction z E) (v : LinearAction z F)
        (c : Equivariant.SummandAction (G := K.G) K.G.model B.bundle)
        (d : Equivariant.SummandAction (G := K.G) K.G.model C.bundle),
        Induced u B c ∧ Induced v C d ∧ ∃ w : Seam c d, Nonempty (Extension i s w)

theorem fromImages (rep : ReplaceImages) : Spec.productData := by
  apply assemble
  intro V _ _ _ K j t mat hv sj ht
  have old := ht
  obtain ⟨r,e,U,mu,su,D,T,a,b,p,model,k,⟨_,_,M,mm,sm,hm,i,hi,_⟩,_⟩ := old
  let z : BaseAction K M := ⟨(· • ·),one_smul _,mul_smul,sm.contMDiff_smul⟩
  let : ContMDiffMul K.G.model ∞ K.G := ⟨K.mul⟩
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  let : CompactSpace M := hm.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨ι,ft,ρ,hρ,hmul,hinj⟩ := mat
  let := Equivariant.secondCountableOfMatrix ρ hρ hinj
  obtain ⟨s,hp,flat,hs,m,n,sm',sn,out⟩ := smoothApprox Equivariant.cutoff p i hm hi
  obtain ⟨W,ho,sub,_,st,⟨f⟩,⟨g⟩⟩ := commonFrames Equivariant.cutoff Equivariant.splitting
    ρ hρ hmul hinj a b s.compact
  let l : Link f g s.K := ⟨ho,st,sub,s.compact,m,n,fun x _ h => (out x h).2.1,
    fun x _ h => (out x h).2.2,fun k x _ => sm'.1 k x,fun k x _ => sn.1 k x,
    f.mapSmooth g sm',g.mapSmooth f sn⟩
  have hl : Link.Matches (p := s) l := fun x hx r ξ he =>
    (flat x hx r ξ he).trans (out x hx).1
  let d := l.realize i (fun h => i.smoothInverse h) hi
  let q := d.ambient hl hs
  have rank (x : M) : Nonempty (d.S.bundle.fiber x ≃ₗ[ℂ] g.Space) := by
    let target : d.Tgt.bundle.fiber x ≃ₗ[ℂ] g.Space := {
      __ := d.Tgt.read x
      invFun := d.Tgt.write x
      left_inv := d.Tgt.write_read x
      right_inv := fun w => (d.Tgt.read_write x w).trans (d.target x w) }
    suffices ∃ ξ : Cotangent M x, Function.Bijective (q.s 1 x ξ) by
      obtain ⟨ξ,hξ⟩ := this
      exact ⟨(LinearEquiv.ofBijective _ hξ).trans target⟩
    by_cases hx : x ∈ i.f '' s.K
    · obtain ⟨y,_,rfl⟩ := hx
      obtain ⟨u,_⟩ := model
      haveI := Module.finrank_pos_iff.mp hv
      obtain ⟨v,hv'⟩ := exists_ne (0 : V)
      let L := u.mfderivToContinuousLinearEquiv (by simp) y
      let ξ : Cotangent U y := (Vertical.metricDual V v).toLinearMap.comp L.toLinearEquiv.toLinearMap
      have hn : ξ ≠ 0 := by
        intro hz
        apply hv'
        apply (Vertical.metricDual V).injective
        rw [map_zero]
        ext w
        obtain ⟨w,rfl⟩ := L.surjective w
        exact LinearMap.congr_fun hz w
      exact ⟨_,q.boundaryInvertible _ _ (BottTrace.push_nonzero i y hn)⟩
    exact ⟨0,d.farIso x hx 0⟩
  obtain ⟨E,F,B,C,u,v,c,d',hc,hd,w,hw⟩ :=
    rep s i z hm hi f.n g.n d.S d.Tgt q d.target rank
      ⟨d.extension s q rfl rfl (d.agreement hl)⟩
  obtain ⟨A,α,pa,ea,ia,fa⟩ := factorOfExtension ⟨ι,ft,ρ,hρ,hmul,hinj⟩ sj ht model hp
    hm i B C u v hi c d' hc hd w hw
  exact ⟨M,⟨hm,z,E,F,u,v,A,α,pa,ea,ia⟩,fa⟩
end Clutch


namespace Images
open Equivariant.Relative.Neighborhood Set
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MulAction K.G M] {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℂ

structure Frames (d : ImageData K.G.model K.G M A) (n : ℕ) where
  atPoint : ∀ x, d.bundle.fiber x ≃ₗ[ℂ] Vec n

namespace Frames
variable {d : ImageData K.G.model K.G M A} (f : Frames d n)

def read (u : M) : A →ₗ[ℂ] Vec n := (f.atPoint u).toLinearMap.comp (d.write u)
def write (u : M) : Vec n →ₗ[ℂ] A := (d.read u).comp (f.atPoint u).symm.toLinearMap

def test (u x : M) : Vec n →L[ℂ] Vec n :=
  ((f.read u).comp ((d.P x).comp (f.write u))).toContinuousLinearMap

lemma testSmooth (u : M) : ContMDiff M.model 𝓘(ℝ,Vec n →L[ℂ] Vec n) ∞ (f.test u) := by
  intro x
  apply smoothFamily (a := fun y => (f.read u).comp ((d.P y).comp (f.write u)))
  intro v
  exact ((f.read u).toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp x
    (d.smooth (f.write u v) x)

def patch (u : M) := {x | (f.test u x).IsInvertible}

lemma opened (u : M) : IsOpen (f.patch u) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (f.testSmooth u).continuous

lemma covers (u : M) : u ∈ f.patch u := by
  refine ⟨ContinuousLinearEquiv.refl ℂ _,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change v = f.atPoint u (d.write u (d.P u (d.read u ((f.atPoint u).symm v))))
  rw [d.fixed,d.write_read,LinearEquiv.apply_symm_apply]

def projection (u x : M) := (f.read u).comp (d.read x)

lemma proj_write (u x : M) (v : Vec n) :
    f.projection u x (d.write x (f.write u v)) = f.test u x v := by
  unfold projection
  rw [LinearMap.comp_apply,d.read_write]
  rfl

lemma projBijective {u x : M} (hx : x ∈ f.patch u) :
    Function.Bijective (f.projection u x) := by
  have sur : Function.Surjective (f.projection u x) := by
    intro v
    refine ⟨d.write x (f.write u ((f.test u x).inverse v)),?_⟩
    rw [f.proj_write]
    exact ((show (f.test u x).IsInvertible from hx).inverse_apply_eq.mp rfl).symm
  letI := Module.Finite.of_injective (f.atPoint x).toLinearMap (f.atPoint x).injective
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f.atPoint x).finrank_eq).mpr sur,sur⟩

open Classical in
def coords (u x : M) : d.bundle.fiber x ≃ₗ[ℂ] Vec n :=
  if h : x ∈ f.patch u then LinearEquiv.ofBijective _ (f.projBijective h) else f.atPoint x

lemma coords_apply {u x : M} (h : x ∈ f.patch u) (w : d.bundle.fiber x) :
    f.coords u x w = f.read u (d.read x w) := by
  rw [coords,dite_eq_left h]
  rfl

lemma coords_inv {u x : M} (h : x ∈ f.patch u) (w : Vec n) :
    (f.coords u x).symm w = d.write x (f.write u ((f.test u x).inverse w)) := by
  apply (f.coords u x).injective
  rw [LinearEquiv.apply_symm_apply,f.coords_apply h]
  exact ((show (f.test u x).IsInvertible from h).inverse_apply_eq.mp rfl).trans
    (f.proj_write u x _).symm

lemma sectionSmooth (u : M) (w : Vec n) {x : M} (hx : x ∈ f.patch u) :
    ContMDiffAt M.model 𝓘(ℝ,A) ∞ (fun y => d.read y ((f.coords u y).symm w)) x := by
  have hi : (f.test u x).IsInvertible := hx
  have hc : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (f.test u x) :=
    hi.contDiffAt_map_inverse.restrict_scalars ℝ
  have hinv := hc.contMDiffAt.comp x (f.testSmooth u x)
  have hw : ContMDiffAt M.model 𝓘(ℝ,Vec n) ∞ (fun y => (f.test u y).inverse w) x :=
    applyFamily (fun y => (f.test u y).inverse.toLinearMap)
      (fun v => ((ContinuousLinearMap.apply ℂ (Vec n) v).restrictScalars ℝ).contMDiff.contMDiffAt.comp x hinv)
      contMDiffAt_const
  have h := applyFamily d.P (fun v => d.smooth v x)
    (((f.write u).toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp x hw)
  apply h.congr_of_eventuallyEq
  filter_upwards [(f.opened u).mem_nhds hx] with y hy
  rw [f.coords_inv hy,d.read_write]
  rfl

def bundle : SmoothBundle M ℂ where
  rank := n
  fiber x := d.bundle.fiber x
  patch := f.patch
  opened := f.opened
  covers := f.covers
  coord := f.coords
  transition := by
    intro u v w j x hx
    have h := ((f.read u).toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp x
      (f.sectionSmooth v w hx.2)
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_pi_module_iff.mp h j).congr_of_eventuallyEq
    filter_upwards [(f.opened u).mem_nhds hx.1] with y hy
    exact congrFun (f.coords_apply hy _) j
end Frames
end Images

namespace Images
open Equivariant.Relative.Neighborhood Set
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MulAction K.G M] {n : ℕ} {d : ImageData K.G.model K.G M A}

def forward (d : ImageData K.G.model K.G M A) (g : K.G) (x : M) :=
  (d.write (g • x)).comp ((d.R g).comp (d.read x))

lemma readForward (g : K.G) (x : M) (w : d.bundle.fiber x) :
    d.read (g • x) (forward d g x w) = d.R g (d.read x w) := by
  simp only [forward,LinearMap.comp_apply,d.read_write,d.comm,inv_smul_smul,d.fixed]

lemma readHEq {x y : M} (h : x = y) {u : d.bundle.fiber x} {v : d.bundle.fiber y}
    (he : d.read x u = d.read y v) : HEq u v := by
  subst y
  exact ((Function.LeftInverse.injective (d.write_read x)) he).heq

lemma forwardBij (d : ImageData K.G.model K.G M A) (g : K.G) (x : M) :
    Function.Bijective (forward d g x) := by
  constructor
  · intro u v h
    apply Function.LeftInverse.injective (d.write_read x)
    have he := (readForward g x u).symm.trans ((congrArg (d.read _) h).trans (readForward g x v))
    have hm := congrArg (d.R g⁻¹) he
    rw [← Module.End.mul_apply,← _root_.map_mul,inv_mul_cancel,map_one,← Module.End.mul_apply,← _root_.map_mul,inv_mul_cancel,map_one] at hm
    exact hm
  · intro w
    refine ⟨d.write x (d.R g⁻¹ (d.read _ w)),?_⟩
    apply Function.LeftInverse.injective (d.write_read _)
    rw [readForward,d.read_write,d.comm,inv_inv,d.fixed,← Module.End.mul_apply,← _root_.map_mul,
      mul_inv_cancel,map_one]
    rfl

variable [hs : ContMDiffSMul K.G.model M.model ∞ K.G M]

def standard (K : CompactGroup) (M : Manifold) [MulAction K.G M]
    [h : ContMDiffSMul K.G.model M.model ∞ K.G M] : BaseAction K M :=
  ⟨(· • ·),one_smul _,mul_smul,h.contMDiff_smul⟩

namespace Frames
variable (f : Frames d n)

def linear : LinearAction (standard K M) f.bundle where
  map g x := LinearEquiv.ofBijective _ (forwardBij d g x)
  one x v := by
    apply readHEq (d := d) (one_smul K.G x)
    change d.read _ (forward d 1 x v) = d.read x v
    refine (readForward 1 x (d := d) v).trans ?_
    rw [map_one]
    rfl
  mul g h x v := by
    apply readHEq (d := d) (mul_smul g h x)
    change d.read _ (forward d (g*h) x v) = d.read _ (forward d g _ (forward d h x v))
    refine (readForward (g*h) x (d := d) v).trans ?_
    refine Eq.trans ?_ (readForward g (h • x) (forward d h x v)).symm
    rw [_root_.map_mul]
    exact congrArg (d.R g) (readForward h x (d := d) v).symm
  smooth := by
    intro u v w j p hp
    have hw := (f.sectionSmooth u w hp.1).comp p
      (contMDiffAt_snd (I := K.G.model) (J := M.model))
    have h := applyFamily (I := K.G.model.prod M.model) (fun q : K.G × M => d.R q.1)
      (fun t => ((d.orbit t).comp contMDiff_fst) p) hw
    have hy := ((f.read v).toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp p h
    apply (contMDiffAt_pi_module_iff.mp hy j).contMDiffWithinAt.congr
    · intro q hq
      change f.coords v (q.1 • q.2) (forward d q.1 q.2 ((f.coords u q.2).symm w)) j = _
      rw [f.coords_apply (show q.1 • q.2 ∈ f.patch v from hq.2),readForward]
      rfl
    · change f.coords v (p.1 • p.2) (forward d p.1 p.2 ((f.coords u p.2).symm w)) j = _
      rw [f.coords_apply (show p.1 • p.2 ∈ f.patch v from hp.2),readForward]
      rfl

abbrev obj := (full f.bundle).bundle

def iso (x : M) : d.bundle.fiber x ≃ₗ[ℂ] f.obj.fiber x := fiberEquiv (full f.bundle) x

def act : Equivariant.SummandAction (G := K.G) K.G.model f.obj :=
  induced f.linear (full f.bundle)

lemma iso_act (g : K.G) (x : M) (w : d.bundle.fiber (g⁻¹ • x)) :
    f.iso x (d.action.act g x w) = f.act.act g x (f.iso _ w) := by
  classical
  let s : ∀ y, d.bundle.fiber y := fun y =>
    if h : g⁻¹ • x = y then Equivariant.moveFiber d.bundle h w else 0
  have hx : s (g⁻¹ • x) = w := by simp [s,Equivariant.moveFiber]
  rw [← hx]
  obtain ⟨y,hy⟩ := onto (standard K M) g x
  change g • y = x at hy
  have eq (z : M) : f.iso z (d.action.act g z (s _)) = f.act.act g z (f.iso _ (s _)) := by
    have h : ∃ y : M, g • y = z := onto (standard K M) g z
    obtain ⟨r,rfl⟩ := h
    apply Subtype.ext
    have hv := induced_law f.linear (full f.bundle) g r (fun x => f.iso x (s x))
    refine Eq.trans ?_ hv.symm
    change ((fiberEquiv (full f.bundle) _).symm (f.iso _ _)) =
      forward d g r ((fiberEquiv (full f.bundle) _).symm (f.iso _ _))
    change (f.iso _).symm (f.iso _ _) = forward d g r ((f.iso _).symm (f.iso _ _))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    apply Function.LeftInverse.injective (d.write_read _)
    change d.read _ (d.move g _ _) = _
    rw [d.read_move,readForward]
    exact congrArg (fun x => d.R g (d.read x (s x))) (inv_smul_smul g r)
  exact eq x

end Frames
end Images

namespace Upgrade
open Equivariant Equivariant.Relative.Neighborhood Psi.Summand Set
variable [MulAction K.G M] [ContMDiffSMul K.G.model M.model ∞ K.G M]
  {D T S R : Psi.Summand M}
  {a : SummandAction (G := K.G) K.G.model D} {b : SummandAction (G := K.G) K.G.model T}
  {c : SummandAction (G := K.G) K.G.model S} {d : SummandAction (G := K.G) K.G.model R}

structure Change (a : SummandAction (G := K.G) K.G.model D)
    (c : SummandAction (G := K.G) K.G.model S) where
  iso : ∀ x, D.fiber x ≃ₗ[ℂ] S.fiber x
  action : ∀ g x w, iso x (a.act g x w) = c.act g x (iso _ w)
  old : ∀ u x, x ∈ D.B.patch u
  input : ∀ u v, ContinuousOn (fun x => D.B.coord u x
    ((iso x).symm (S.project x ((S.B.coord u x).symm v))).val) (S.B.patch u)
  output : ∀ u v, ContinuousOn (fun x => S.B.coord u x
    (iso x (D.project x ((D.B.coord u x).symm v))).val) (S.B.patch u)

def change {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {p : ImageData K.G.model K.G M A} {n : ℕ} (f : Images.Frames p n) :
    Change p.action f.act where
  iso := f.iso
  action := f.iso_act
  old _ _ := trivial
  input u v x hx := by
    have h := ((ImageData.coord A).toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp
      (f.sectionSmooth u v hx).continuousAt)
    apply h.continuousWithinAt.congr
    · intro y _
      change ((f.iso y).symm (f.iso y ((f.coords u y).symm v))).val =
        ImageData.coord A (p.read y ((f.coords u y).symm v))
      rw [LinearEquiv.symm_apply_apply]
      exact ((ImageData.coord A).apply_symm_apply _).symm
    · change ((f.iso x).symm (f.iso x ((f.coords u x).symm v))).val =
        ImageData.coord A (p.read x ((f.coords u x).symm v))
      rw [LinearEquiv.symm_apply_apply]
      exact ((ImageData.coord A).apply_symm_apply _).symm
  output u v := by
    let w := (ImageData.coord A).symm v
    have h := (f.read u).toContinuousLinearMap.continuous.comp (p.smooth w).continuous
    apply h.continuousOn.congr
    intro x hx
    change f.coords u x ((f.iso x).symm (f.iso x (p.bundle.project x v))) =
      f.read u (p.P x w)
    rw [LinearEquiv.symm_apply_apply,f.coords_apply hx]
    have he : p.bundle.project x v = p.write x w := by
      change p.bundle.project x v = p.bundle.project x (ImageData.coord A ((ImageData.coord A).symm v))
      rw [LinearEquiv.apply_symm_apply]
    rw [he,p.read_write]

variable {X : Type} [TopologicalSpace X] {Z : Set X}
lemma applyCont {m n : ℕ} (L : X → (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    {v : X → Fin m → ℂ} (h : ∀ w, ContinuousOn (fun x => L x w) Z)
    (hv : ContinuousOn v Z) : ContinuousOn (fun x => L x (v x)) Z := by
  apply ContinuousOn.congr (f := fun x => ∑ j, v x j • L x (Pi.single j 1))
    (continuousOn_finsetSum _ fun j _ => ((continuous_apply j).comp_continuousOn hv).smul (h _))
  intro x _
  conv_lhs => dsimp only; rw [pi_eq_sum_univ' (v x)]
  simp only [map_sum,map_smul]

lemma project_self (D : Psi.Summand M) (x : M) (w : D.fiber x) :
    D.project x w.val = w := Subtype.ext (sub_eq_zero.mp w.property)

variable (f : Change a c) (t : Change b d)

lemma Change.out (f : Change a c) (u : M) {x : X → M} (hx : ContinuousOn x Z)
    (hu : MapsTo x Z (S.B.patch u)) {w : ∀ p, D.fiber (x p)}
    (hw : ContinuousOn (fun p => D.B.coord u (x p) (w p).val) Z) :
    ContinuousOn (fun p => S.B.coord u (x p) (f.iso _ (w p)).val) Z := by
  let L : X → (Fin D.B.rank → ℂ) →ₗ[ℂ] (Fin S.B.rank → ℂ) := fun p =>
    (S.B.coord u _).toLinearMap.comp ((S.fiber _).subtype.comp
      ((f.iso (x p)).toLinearMap.comp ((D.project _).comp (D.B.coord u _).symm.toLinearMap)))
  refine (applyCont L (fun v => (f.output u v).comp hx hu) hw).congr ?_
  intro p _
  simp only [L,LinearMap.comp_apply,LinearEquiv.coe_coe,Submodule.subtype_apply,
    LinearEquiv.symm_apply_apply,project_self]

lemma Change.inp (f : Change a c) (u : M) {x : X → M} (hx : ContinuousOn x Z)
    (hu : MapsTo x Z (S.B.patch u)) {n : ℕ}
    (L : ∀ p : X, D.fiber (x p) →ₗ[ℂ] (Fin n → ℂ))
    (hL : ∀ v, ContinuousOn (fun p => L p (D.project _ ((D.B.coord u _).symm v))) Z)
    (v : Fin S.B.rank → ℂ) :
    ContinuousOn (fun p => L p ((f.iso _).symm (S.project _ ((S.B.coord u _).symm v)))) Z := by
  let L' := fun p => (L p).comp ((D.project _).comp (D.B.coord u _).symm.toLinearMap)
  refine (applyCont L' hL ((f.input u v).comp hx hu)).congr ?_
  intro p _
  simp only [L',Function.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,project_self]

def changeSym (f : Change a c) (t : Change b d) (σ : D.Symb T) : S.Symb R := fun x ξ =>
  (t.iso x).toLinearMap.comp ((σ x ξ).comp (f.iso x).symm.toLinearMap)

lemma inverseAction (f : Change a c) (g : K.G) (x : M) (w : D.fiber x) :
    inverseAct c g x (f.iso x w) = f.iso _ (inverseAct a g x w) := by
  rw [← Control.act_inverseAct a g x w,f.action,inverseAct_act,inverseAct_act]

def seam (f : Change a c) (t : Change b d) (q : Seam a b) : Seam c d where
  K := q.K
  compact := q.compact
  stable := q.stable
  s r := changeSym f t (q.s r)
  continuous := by
    intro u v
    let X := ℝ × M × ℝ × (Fin M.dim → ℝ)
    let x : X → M := fun p => p.2.1
    let L := fun p : X => q.s p.2.2.1 (x p) (cov u (x p) p.2.2.2)
    have hx : Continuous x := continuous_snd.fst
    apply t.out u (x := x) (w := fun p => L p ((f.iso _).symm
      (S.project _ ((S.B.coord u _).symm v)))) hx.continuousOn (fun _ h => h.2.1.2)
    refine f.inp u hx.continuousOn (fun _ h => h.2.1.1.2)
      (fun p => (T.B.coord u _).toLinearMap.comp ((T.fiber _).subtype.comp (L p))) ?_ v
    intro w
    exact (q.continuous u w).mono fun p h =>
      ⟨h.1,⟨⟨h.2.1.1.1,f.old _ _⟩,t.old _ _⟩,h.2.2⟩
  iso x r ξ h := (t.iso x).bijective.comp ((q.iso x r ξ h).comp (f.iso x).symm.bijective)
  rays x r ξ h l hl := by unfold changeSym; rw [q.rays x r ξ h l hl]
  center x hx ξ := by unfold changeSym; rw [q.center x hx ξ]
  invariant := by
    intro g x r ξ h
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := (f.iso x).surjective w
    change d.act g x (t.iso (g⁻¹ • x) (q.s r (g⁻¹ • x) (Excision.push (backMap K.G.model g) x ξ)
      ((f.iso (g⁻¹ • x)).symm (inverseAct c g x (f.iso x v))))) =
      t.iso x (q.s r x ξ ((f.iso x).symm (f.iso x v)))
    rw [inverseAction,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,← t.action]
    exact congrArg (t.iso x) (LinearMap.congr_fun (q.invariant g x r ξ h) v)

lemma symmAction (f : Change a c) (g : K.G) (x : M) (w : S.fiber (g⁻¹ • x)) :
    (f.iso x).symm (c.act g x w) = a.act g x ((f.iso _).symm w) := by
  rw [LinearEquiv.symm_apply_eq,f.action,LinearEquiv.apply_symm_apply]

variable {U : Manifold} [MulAction K.G U] [ContMDiffSMul K.G.model U.model ∞ K.G U]
  {P Q : Psi.Summand U} {u : SummandAction (G := K.G) K.G.model P}
  {v : SummandAction (G := K.G) K.G.model Q}
  {i : D01_02.Inclusion U M} {W : Set U} {p : Seam u v} {q : Seam a b}

def along (f : Change a c) (l : Along i W u a) : Along i W u c where
  f x := (f.iso _).toLinearMap.comp (l.f x)
  continuous := by
    intro j k w
    refine f.out k (x := i.f) (w := fun x => l.f x (P.project x ((P.B.coord j x).symm w)))
      i.embedding.continuous.continuousOn (fun _ h => h.2.2) ?_
    exact (l.continuous j k w).mono fun x hx => ⟨hx.1,hx.2.1,f.old _ _⟩
  equiv := by
    intro g x hx s r hr
    have h := l.equiv g x hx s (fun y => (f.iso y).symm (r y)) (by
      intro y hy
      exact (f.iso _).symm_apply_eq.mpr (hr y hy))
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,h,f.action,LinearEquiv.apply_symm_apply]

def kerEquiv {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] (L : X →ₗ[ℂ] Z) (e : Y ≃ₗ[ℂ] X) :
    LinearMap.ker (L.comp e.toLinearMap) ≃ₗ[ℂ] LinearMap.ker L where
  toFun w := ⟨e w.val,w.property⟩
  invFun w := ⟨e.symm w.val,by
    change L (e (e.symm w.val)) = 0
    rw [e.apply_symm_apply]
    exact w.property⟩
  left_inv w := Subtype.ext (e.symm_apply_apply _)
  right_inv w := Subtype.ext (e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)

def extend (f : Change a c) (t : Change b d) (l : Extension i p q) :
    Extension i p (seam f t q) where
  W := l.W
  opened := l.opened
  stable := l.stable
  core := l.core
  image := l.image
  src := along f l.src
  dst := along t l.dst
  back x := (l.back x).comp (f.iso _).symm.toLinearMap
  retract := by
    intro x hx w
    change l.back x ((f.iso _).symm (f.iso _ (l.src.f x w))) = w
    rw [LinearEquiv.symm_apply_apply,l.retract x hx w]
  continuous := by
    intro j k w
    refine f.inp j (x := i.f) i.embedding.continuous.continuousOn (fun _ h => h.2.1)
      (fun x => (P.B.coord k x).toLinearMap.comp ((P.fiber x).subtype.comp (l.back x))) ?_ w
    exact fun z => (l.continuous j k z).mono fun x hx => ⟨hx.1,f.old _ _,hx.2.2⟩
  equiv := by
    intro g x hx r s h
    change l.back x ((f.iso _).symm (c.act g _ _)) = _
    rw [symmAction]
    exact l.equiv g x hx (fun y => (f.iso y).symm (r y)) s h
  extra x := (t.iso _).toLinearMap.comp ((l.extra x).comp (f.iso _).symm.toLinearMap)
  regular := by
    intro j k w
    refine t.out k (x := i.f) (w := fun x => l.extra x ((f.iso _).symm
      (S.project _ ((S.B.coord j _).symm w)))) i.embedding.continuous.continuousOn
      (fun _ h => h.2.2) ?_
    refine f.inp j (x := i.f) i.embedding.continuous.continuousOn (fun _ h => h.2.1)
      (fun x => (T.B.coord k _).toLinearMap.comp ((T.fiber _).subtype.comp (l.extra x))) ?_ w
    exact fun z => (l.regular j k z).mono fun x hx => ⟨hx.1,f.old _ _,t.old _ _⟩
  intertwine := by
    intro g x hx r s h
    have he := l.intertwine g x hx (fun y => (f.iso y).symm (r y))
      (fun y => (t.iso y).symm (s y)) (fun y hy => (t.iso _).symm_apply_eq.mpr (h y hy))
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,symmAction,he,t.action,
      LinearEquiv.apply_symm_apply]
  target := by
    intro x hx
    let j := kerEquiv (l.back x) (f.iso (i.f x)).symm
    have h := (t.iso (i.f x)).bijective.comp ((l.target x hx).comp
      (Function.bijective_id.prodMap j.bijective))
    have transport {X Y : Type} {L H : X → Y} (hL : Function.Bijective L)
        (eq : ∀ w, L w = H w) : Function.Bijective H := (funext eq : L = H) ▸ hL
    refine transport h ?_
    intro w
    exact map_add (t.iso (i.f x)) (l.dst.f x w.1) (l.extra x (j w.2).val)
  block := by
    intro x hx r ξ he v w
    let j := kerEquiv (l.back x) (f.iso (i.f x)).symm
    change t.iso _ (q.s r _ _ ((f.iso _).symm (f.iso _ (l.src.f x v) + w.val))) =
      t.iso _ (l.dst.f x _) + t.iso _ (l.extra x (j w).val)
    rw [map_add,LinearEquiv.symm_apply_apply,← map_add]
    exact congrArg (t.iso _) (l.block x hx r ξ he v (j w))

end Upgrade

theorem replaceImages : ReplaceImages := by
  intro K U M mu su D T a b s i z
  letI := base z
  letI := regular z
  intro _ _ m n S R q hr rank h
  let f : Images.Frames S n := ⟨fun x => Classical.choice (rank x)⟩
  let t : Images.Frames R n := ⟨fun x => {
    __ := R.read x
    invFun := R.write x
    left_inv := R.write_read x
    right_inv := fun w => (R.read_write x w).trans (hr x w) }⟩
  obtain ⟨l⟩ := h
  exact ⟨f.bundle,t.bundle,full f.bundle,full t.bundle,f.linear,t.linear,f.act,t.act,
    induced_law f.linear _,induced_law t.linear _,Upgrade.seam (Upgrade.change f) (Upgrade.change t) q,
    ⟨Upgrade.extend (Upgrade.change f) (Upgrade.change t) l⟩⟩

theorem productData : Spec.productData := fromImages replaceImages

end IndexGeometry.GEO12.Support.BottProductData
