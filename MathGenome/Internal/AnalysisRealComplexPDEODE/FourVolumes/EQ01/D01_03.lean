import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SeriesBound

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer FourVolumes.EQ01.FirstRecurrence
open FourVolumes.EQ01.SeriesBound.Spec
open scoped Classical
namespace FourVolumes.EQ01.D01_03
variable {d N : ℕ}
variable {K : Type} [RCLike K]
abbrev Xs (K : Type) (d : ℕ) := Fin d → K
abbrev ST (K : Type) (d : ℕ) := Option (Fin d) → K
abbrev Field (K : Type) (d N : ℕ) := ST K d → Fin N → K

def emb (K : Type) [RCLike K] (d : ℕ) : Xs K d →L[K] ST K d :=
  ContinuousLinearMap.pi (fun j => j.elim 0 (fun i => ContinuousLinearMap.proj i))

lemma emb_apply (x : Xs K d) : emb K d x = fun j => j.elim 0 x := by
  funext j
  cases j <;> rfl

lemma compAna {E I : Type} [NormedAddCommGroup E] [NormedSpace K E] [Fintype I]
    {f : E → I → K} {x : E} (h : AnalyticAt K f x) (i : I) :
    AnalyticAt K (fun y => f y i) x :=
  ((ContinuousLinearMap.proj i : (I → K) →L[K] K).analyticAt _).comp h

def basisDir (K : Type) [RCLike K] {D : Type} (j : D) : D → K := Pi.single j 1

lemma traceCoeff (α : Option (Fin d) →₀ ℕ) :
    α none = 0 → ∀ f : ST K d → K, AnalyticAt K f 0 →
      (∀ᶠ x in 𝓝 0, f (emb K d x) = 0) → coeff α (taylor 0 f) = 0 := by
  induction α using coeffInduction with
  | hz =>
    intro _ f _ he
    rw [coeff_zero_eq_constantCoeff, coeffTaylorZero]
    simpa using he.self_of_nhds
  | hs α j ih =>
    intro ha f hf he
    cases j with
    | none => simp at ha
    | some j =>
      simp at ha
      have h : f ∘ emb K d =ᶠ[𝓝 0] (0 : Xs K d → K) := he
      have ht : Tendsto (emb K d) (𝓝 0) (𝓝 0) := by
        simpa using (emb K d).continuous.tendsto 0
      have es : emb K d (basisDir K j) = basisDir K (some j) := by
        ext k
        cases k <;> simp [emb_apply, basisDir, Pi.single_apply]
      suffices coeff (α + Finsupp.single (some j) 1) (taylor 0 f) =
          coeff (α + Finsupp.single (some j) 1) 0 by simpa using this
      apply coeffStep
      rw [← taylorDiff hf, show coeff α (diff (some j) (0 : Scalar (Option (Fin d)) K)) = 0 by simp [diff]]
      apply ih ha _ (analyticPartial hf _)
      filter_upwards [partialCongr h j, ht.eventually hf.eventually_analyticAt] with x hx ax
      unfold partialAt at *
      rw [fderiv_comp x ax.differentiableAt (emb K d).differentiableAt,
        ContinuousLinearMap.comp_apply, (emb K d).hasFDerivAt.fderiv] at hx
      erw [es] at hx
      simpa [basisDir, Pi.single_apply] using! hx

lemma solForm {G : FirstRhs d N K} {v : Field K d N} (hg : AnalyticAt K G 0)
    (hv : FirstSolution 0 G 0 v) : FirstFormal 0 G 0 (vectorTaylor 0 v) := by
  have e : (fun i : Option (Fin d) => i.elim 0 (0 : Xs K d)) = 0 :=
    (emb_apply 0).symm.trans (map_zero _)
  unfold FirstSolution at hv
  dsimp only at hv
  rw [e] at hv
  obtain ⟨av,tr,eq⟩ := hv
  have hz : TraceZero (vectorTaylor 0 v) := by
    intro i α ha
    apply traceCoeff α ha _ (compAna av i)
    filter_upwards [tr] with x hx
    rw [emb_apply]
    exact congrFun hx i
  have aj : AnalyticAt K (jet v) 0 := by
    apply AnalyticAt.pi (f := fun j z => jet v z j)
    rintro (j | i | ⟨i,j⟩)
    · exact (ContinuousLinearMap.proj j : ST K d →L[K] K).analyticAt _
    · exact compAna av i
    · exact analyticPartial (compAna av i) (some j)
  have tj (j : Args d N) : taylor 0 (fun z => jet v z j) = inputs (vectorTaylor 0 v) j := by
    rcases j with j | i | ⟨i,j⟩
    · exact taylorProj j
    · rfl
    · exact taylorDiff (compAna av i) (some j)
  have ej : jet v 0 = 0 := by
    ext j
    simpa only [← tj j, coeffTaylorZero] using! inputsZero hz j
  have ei : (fun j => taylor 0 (inc 0 (jet v) j)) = inputs (vectorTaylor 0 v) := by
    funext j
    unfold inc
    simp only [ej, Pi.zero_apply, sub_zero]
    exact tj j
  have harg : arguments (0 : K) (0 : Xs K d) (0 : FirstJet d N → K) = 0 := by
    funext j
    rcases j with (_ | _) | _ <;> rfl
  unfold FirstFormal
  dsimp only
  rw [initialZeroOver]
  simp only [Pi.zero_apply, show (fun _ : Xs K d => (0 : K)) = 0 from rfl,
    taylorZero, traceEquiv, formalRhs, harg, map_zero, sub_zero]
  refine ⟨hz, fun j => inputsZero hz (.inr j), ?_⟩
  intro i
  have af : AnalyticAt K (fun y => G y i) (jet v 0) := by rw [ej]; exact compAna hg i
  have he : partialAt none (fun z => v z i) =ᶠ[𝓝 0] (fun y => G y i) ∘ jet v := by
    filter_upwards [eq] with y hy
    have ey : (fun j : Option (Fin d) => j.elim (y none) (fun k => y (some k))) = y := by
      ext j
      cases j <;> rfl
    specialize hy i
    rw [arguments, ey] at hy
    exact hy
  have hh := taylorCongr he
  rw [taylorDiff (compAna av i), taylorSubst aj af, ei, ej] at hh
  exact hh

lemma centered (G : FirstRhs d N K) (hg : AnalyticAt K G 0) :
    ∃ u, FirstSolution 0 G 0 u ∧ ∀ v, FirstSolution 0 G 0 v → v =ᶠ[𝓝 0] u := by
  obtain ⟨V,hV,_,uniq⟩ := recurrenceOver G hg
  obtain ⟨M,R,hm,hr,maj⟩ := Majorants.common (fun i y => G y i) (compAna hg)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := SeriesBound.bound_over K M R N d hm hr
  obtain ⟨_,u,hu,eu,_⟩ := hb G hg maj V hV
  refine ⟨u,hu,?_⟩
  intro v hv
  have ev := uniq _ (solForm hg hv)
  have e : (fun i : Option (Fin d) => i.elim 0 (0 : Xs K d)) = 0 :=
    (emb_apply 0).symm.trans (map_zero _)
  have av := hv.1
  have au := hu.1
  rw [e] at av au
  have hh : ∀ᶠ y in 𝓝 0, ∀ i, v y i = u y i :=
    eventually_all.mpr fun i => SeriesBound.germEq (compAna av i) (compAna au i)
      (congrFun (ev.trans eu.symm) i)
  exact hh.mono fun _ h => funext h

def space (K : Type) [RCLike K] (d : ℕ) : ST K d →L[K] Xs K d :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (some i))

def shift (x : Xs K d) (g : FirstData d N K) (z : Args d N → K) :=
  z + arguments 0 x (firstInitial g (x + fun j => z (.inl (some j))))

variable {x : Xs K d} {g : FirstData d N K} {F : FirstRhs d N K}

lemma shiftAna (h : FirstAnalytic x F g) : AnalyticAt K (F ∘ shift x g) 0 := by
  have ez : shift x g 0 = arguments 0 x (firstInitial g x) := by
    unfold shift
    rw [zero_add, show (fun j : Fin d => (0 : Args d N → K) (.inl (some j))) = 0 from rfl,
      add_zero]
  have ha : AnalyticAt K F (shift x g 0) := by rw [ez]; exact h.2
  apply ha.comp
  let L : (Args d N → K) →L[K] Xs K d :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl (some i))
  have ax : AnalyticAt K (fun z => x + L z) 0 :=
    analyticAt_const.add (L.analyticAt _)
  have ae : AnalyticAt K (firstInitial g) (x + L 0) := by
    rw [map_zero, add_zero]
    apply AnalyticAt.pi (f := fun i y => firstInitial g y i)
    rintro (i | ⟨i,j⟩)
    · exact compAna h.1 i
    · exact analyticPartial (compAna h.1 i) j
  unfold shift
  apply AnalyticAt.add analyticAt_id
  apply AnalyticAt.pi (f := fun i z => arguments 0 x (firstInitial g (x + L z)) i)
  rintro (i | j)
  · exact analyticAt_const
  · exact compAna (ae.comp (f := fun z => x + L z) ax) j

def PDE (F : FirstRhs d N K) (u : Field K d N) (y : ST K d) :=
  ∀ i, partialAt none (fun z => u z i) y = F (jet u y) i

lemma solIff (u : Field K d N) : FirstSolution x F g u ↔
    AnalyticAt K u (emb K d x) ∧ (∀ᶠ y in 𝓝 x, u (emb K d y) = g y) ∧
    ∀ᶠ y in 𝓝 (emb K d x), PDE F u y := by
  have e (y : ST K d) : (fun i : Option (Fin d) => i.elim (y none) (fun j => y (some j))) = y := by
    ext i
    cases i <;> rfl
  simp only [FirstSolution, emb_apply, arguments, e, PDE, jet]

variable {u v : Field K d N}

lemma derivShift (rel : ∀ z, u (emb K d x + z) = v z + g (x + space K d z))
    (z : ST K d) (hu : AnalyticAt K u (emb K d x + z)) (hv : AnalyticAt K v z)
    (hg : AnalyticAt K g (x + space K d z)) (i : Fin N) (j : Option (Fin d)) :
    partialAt j (fun w => u w i) (emb K d x + z) =
    partialAt j (fun w => v w i) z +
      fderiv K (fun w => g w i) (x + space K d z) (space K d (basisDir K j)) := by
  have e : (fun w => u (emb K d x + w) i) =
      fun w => v w i + g (x + space K d w) i := funext fun w => congrFun (rel w) i
  have ht : HasFDerivAt (fun w => emb K d x + w) (ContinuousLinearMap.id K (ST K d)) z :=
    (hasFDerivAt_id (𝕜 := K) z).const_add _
  have hs : HasFDerivAt (fun w => x + space K d w) (space K d) z :=
    (space K d).hasFDerivAt.const_add _
  have hl := (compAna hu i).differentiableAt.hasFDerivAt.comp z ht
  have hr := (compAna hv i).differentiableAt.hasFDerivAt.add
    ((compAna hg i).differentiableAt.hasFDerivAt.comp z hs)
  simp only [Function.comp_def] at hl hr
  rw [e] at hl
  exact DFunLike.congr_fun (hl.unique hr) (basisDir K j)

lemma pdeShift (rel : ∀ z, u (emb K d x + z) = v z + g (x + space K d z))
    (z : ST K d) (hu : AnalyticAt K u (emb K d x + z)) (hv : AnalyticAt K v z)
    (hg : AnalyticAt K g (x + space K d z)) :
    PDE F u (emb K d x + z) ↔ PDE (F ∘ shift x g) v z := by
  have h := derivShift rel z hu hv hg
  have et : space K d (basisDir K none) = 0 := by
    ext k
    change (basisDir K none : ST K d) (some k) = 0
    simp [basisDir]
  have es (j : Fin d) : space K d (basisDir K (some j)) = basisDir K j := by
    ext k
    change (basisDir K (some j) : ST K d) (some k) = _
    simp [basisDir, Pi.single_apply]
  have ej : jet u (emb K d x + z) = shift x g (jet v z) := by
    funext k
    rcases k with (j | i | ⟨i,j⟩)
    · change (emb K d x + z) j = z j + j.elim 0 x
      rw [emb_apply, Pi.add_apply, add_comm]
    · exact congrFun (rel z) i
    · have hd := h i (some j)
      erw [es j] at hd
      exact hd
  unfold PDE
  rw [ej]
  apply forall_congr'
  intro i
  have hd := h i none
  erw [et, map_zero, add_zero] at hd
  rw [hd]
  rfl

lemma translateEv {E : Type} [NormedAddCommGroup E] (a : E) (P : E → Prop) :
    (∀ᶠ y in 𝓝 a, P y) ↔ ∀ᶠ z in 𝓝 0, P (a + z) := by
  constructor
  · have ht : Tendsto (fun z => a + z) (𝓝 0) (𝓝 a) := by
      simpa using! (continuous_const.add continuous_id : Continuous (fun z => a + z)).tendsto 0
    exact ht.eventually
  · have ht : Tendsto (fun z => z - a) (𝓝 a) (𝓝 0) := by
      simpa using! (continuous_id.sub continuous_const : Continuous (fun z => z - a)).tendsto a
    intro h
    filter_upwards [ht.eventually h] with y hy
    simpa using hy

lemma solutionShift (rel : ∀ z, u (emb K d x + z) = v z + g (x + space K d z))
    (hu : AnalyticAt K u (emb K d x)) (hv : AnalyticAt K v 0) (hg : AnalyticAt K g x) :
    FirstSolution x F g u ↔ FirstSolution 0 (F ∘ shift x g) 0 v := by
  rw [solIff, solIff, map_zero, and_iff_right hu, and_iff_right hv,
    translateEv x, translateEv (emb K d x)]
  apply and_congr
  · have e (y : Xs K d) : space K d (emb K d y) = y := rfl
    simp [map_add, rel, e]
  · have ht : Tendsto (fun z => x + space K d z) (𝓝 0) (𝓝 x) := by
      simpa using! (continuous_const.add (space K d).continuous :
        Continuous (fun z => x + space K d z)).tendsto 0
    apply eventually_congr
    filter_upwards [(translateEv _ _).mp hu.eventually_analyticAt,
      hv.eventually_analyticAt, ht.eventually hg.eventually_analyticAt] with z a b c
    exact pdeShift rel z a b c

theorem firstOrderOver (x : Xs K d) (F : FirstRhs d N K) (g : FirstData d N K)
    (h : FirstAnalytic x F g) :
    ∃ u, FirstSolution x F g u ∧
      ∀ v, FirstSolution x F g v → SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u := by
  obtain ⟨v,hv,uniq⟩ := centered _ (shiftAna h)
  have av := (solIff v).mp hv |>.1
  rw [map_zero] at av
  let u : Field K d N := fun y => v (y - emb K d x) + g (space K d y)
  have rel (z : ST K d) : u (emb K d x + z) = v z + g (x + space K d z) := by
    simp only [u, add_sub_cancel_left, map_add]
    rfl
  have au : AnalyticAt K u (emb K d x) := by
    have a : AnalyticAt K v (emb K d x - emb K d x) := by rwa [sub_self]
    have b : AnalyticAt K g (space K d (emb K d x)) := h.1
    exact (a.comp (f := fun y => y - emb K d x) (analyticAt_id.sub analyticAt_const)).add
      (b.comp ((space K d).analyticAt _))
  refine ⟨u, (solutionShift rel au av h.1).mpr hv, ?_⟩
  intro w hw
  have aw := ((solIff w).mp hw).1
  let t : Field K d N := fun z => w (emb K d x + z) - g (x + space K d z)
  have rt (z : ST K d) : w (emb K d x + z) = t z + g (x + space K d z) :=
    (sub_add_cancel _ _).symm
  have at' : AnalyticAt K t 0 := by
    have a : AnalyticAt K w (emb K d x + 0) := by rwa [add_zero]
    have b : AnalyticAt K g (x + space K d 0) := by rw [map_zero, add_zero]; exact h.1
    exact (a.comp (f := fun z => emb K d x + z) (analyticAt_const.add analyticAt_id)).sub
      (b.comp (f := fun z => x + space K d z) (analyticAt_const.add ((space K d).analyticAt _)))
  have he := uniq t ((solutionShift rt aw at' h.1).mp hw)
  rw [← emb_apply]
  apply (translateEv (emb K d x) (fun y => w y = u y)).mpr
  filter_upwards [he] with z hz
  rw [rt, rel, hz]

theorem firstOrder : Spec.firstOrderType := fun x F g => firstOrderOver x F g

theorem holomorphicFirstOrder : Spec.holomorphicFirstOrderType :=
  fun x F g => firstOrderOver x F g

section RealCoordinates
open Spec
variable {m : ℕ} (e : CValues N ≃L[ℝ] (Fin m → ℝ))

/-- Decode the dependent variables and each column of the spatial Jacobian. -/
def decodeArgs (z : Args d m → ℝ) : CArgs d N :=
  (fun j => z (.inl j), e.symm (fun i => z (.inr (.inl i))),
    fun j => e.symm (fun i => z (.inr (.inr (i,j)))))

lemma decodeAnalytic (z : Args d m → ℝ) : AnalyticAt ℝ (decodeArgs e) z := by
  have h {I : Type} [Fintype I] (f : I → Args d m) :
      AnalyticAt ℝ (fun w : Args d m → ℝ => fun i => w (f i)) z :=
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (f i)) :
      (Args d m → ℝ) →L[ℝ] (I → ℝ)).analyticAt _
  apply AnalyticAt.prod (h Sum.inl)
  apply AnalyticAt.prod ((e.symm.analyticAt _).comp (h (fun i => .inr (.inl i))))
  apply AnalyticAt.pi (f := fun (j : Fin d) (w : Args d m → ℝ) => e.symm (fun i => w (.inr (.inr (i,j)))))
  intro j
  exact (e.symm.analyticAt _).comp (h (fun i => .inr (.inr (i,j))))

lemma coordPartial {D : Type} [Fintype D] [dec : DecidableEq D] {u : (D → ℝ) → CValues N} {y : D → ℝ}
    (hu : AnalyticAt ℝ u y) (j : D) (i : Fin m) :
    partialAt j (fun z => e (u z) i) y = e (fderiv ℝ u y (Pi.single j 1)) i := by
  let L := (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).comp e.toContinuousLinearMap
  have h := L.hasFDerivAt.comp y hu.differentiableAt.hasFDerivAt
  unfold partialAt
  rw [show (fun a b : D => Classical.propDecidable (a = b)) = dec from Subsingleton.elim _ _]
  exact DFunLike.congr_fun h.fderiv (Pi.single j 1)

lemma decodeInitial {g : Xs ℝ d → CValues N} {a : Xs ℝ d} (hg : AnalyticAt ℝ g a) :
    decodeArgs e (arguments 0 a (firstInitial (e ∘ g) a)) = cInitial a g := by
  simp only [decodeArgs, arguments, firstInitial, Sum.elim_inl, Sum.elim_inr,
    coordPartial e hg, cInitial, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

lemma decodeJet {u : RealST d → CValues N} {y : RealST d} (hu : AnalyticAt ℝ u y) :
    decodeArgs e (jet (e ∘ u) y) = cJet u y := by
  simp only [decodeArgs, jet, Sum.elim_inl, Sum.elim_inr,
    coordPartial e hu, cJet, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

def realRhs (H : CArgs d N → CValues N) : FirstRhs d m ℝ := e ∘ H ∘ decodeArgs e

lemma coordSolution (a : Xs ℝ d) (H : CArgs d N → CValues N) (b : Xs ℝ d → CValues N)
    (u : RealST d → CValues N) (hu : AnalyticAt ℝ u (emb ℝ d a)) :
    CSolution a H b u ↔ FirstSolution a (realRhs e H) (e ∘ b) (e ∘ u) := by
  rw [solIff, CSolution]
  simp only [← emb_apply, and_iff_right hu, and_iff_right ((e.analyticAt _).comp hu)]
  apply and_congr
  · simp only [Function.comp_apply, e.injective.eq_iff]
  · apply eventually_congr
    filter_upwards [hu.eventually_analyticAt] with y hy
    unfold PDE realRhs
    rw [← e.injective.eq_iff, funext_iff]
    simp only [coordPartial e hy, Function.comp_apply, decodeJet e hy]

end RealCoordinates
open Spec in
theorem complexFirstOrder : Spec.complexFirstOrderType := by
  intro d N a H b hb hH
  let m := Module.finrank ℝ (CValues N)
  let e : CValues N ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have ha : FirstAnalytic a (realRhs e H) (e ∘ b) := by
    refine ⟨(e.analyticAt _).comp hb, ?_⟩
    have hh : AnalyticAt ℝ H (decodeArgs e (arguments 0 a (firstInitial (e ∘ b) a))) := by
      rwa [decodeInitial e hb]
    exact (e.analyticAt _).comp (hh.comp (decodeAnalytic e _))
  obtain ⟨w,hw,uniq⟩ := firstOrder a _ _ ha
  let u := e.symm ∘ w
  have au : AnalyticAt ℝ u (emb ℝ d a) :=
    (e.symm.analyticAt _).comp ((solIff w).mp hw).1
  have eu : e ∘ u = w := funext fun y => e.apply_symm_apply (w y)
  refine ⟨u, (coordSolution e a H b u au).mpr (by rwa [eu]), ?_⟩
  intro v hv
  have av : AnalyticAt ℝ v (emb ℝ d a) := by rw [emb_apply]; exact hv.1
  have he := uniq _ ((coordSolution e a H b v av).mp hv)
  filter_upwards [he] with y hy
  exact e.injective (hy.trans (congrFun eu.symm y))

end FourVolumes.EQ01.D01_03
