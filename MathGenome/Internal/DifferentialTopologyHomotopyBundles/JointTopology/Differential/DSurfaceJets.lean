import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSurfaceJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace JointTopology.SurfaceJets
noncomputable section
open SmoothManifolds JetAtlas RankJets Filter Topology
set_option backward.isDefEq.respectTransparency false
universe u v

private theorem pre {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : X → Y) (p : X)
    (hs : ContDiff ℝ (⊤ : ℕ∞) G) (h : Function.Surjective (fderiv ℝ G p))
    {s : Set Y} {n : ℕ} (hd : CodimAt s (G p) n) : CodimAt (G ⁻¹' s) p n := by
  obtain ⟨V,i,j,k,hv,g,hg⟩ := hd
  refine ⟨V,i,j,k,hv,g ∘ G,pullback (G := G)
    ⟨Set.univ,isOpen_univ,Set.mem_univ _,hs.contDiffOn⟩ hg ?_⟩
  exact (LinearMap.ker (fderiv ℝ g (G p)).toLinearMap).mkQ_surjective.comp h

theorem zeroLaw : zeroType := by
  intro p hp
  have h := coordinate_codim (first p)
  rw [hp] at h
  have hs := DJetAtlas.splitLaw (k := 1) (r := 3) (by decide) 2 2
  exact pre first p hs.1 (hs.2 p) h

theorem coverLaw : coverType.{u,v} := by
  intro α β M N _ _ S T hS hT
  obtain ⟨t,_,_,sc,_,_,e,cov,he,_⟩ := DJetAtlas.atlasLaw S T hS hT 3
  obtain ⟨I,hI,hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => (e i).source) (fun i => (e i).open_source)
  refine ⟨I,hI,fun z => ?_⟩
  have hz : z ∈ ⋃ i, (e i).source := Set.mem_iUnion.mpr (cov z)
  rw [← hU] at hz
  obtain ⟨i,hi,hz⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨i,hi,e i z,((he i).2.2 z _).mpr ⟨hz,rfl⟩⟩

@[fun_prop] theorem entrySmooth (k w i) :
    ContDiff ℝ (⊤ : ℕ∞) (entry k w i) := by
  let L : J →ₗ[ℝ] ℝ := { toFun := entry k w i
                         map_add' := by intros; rfl
                         map_smul' := by intros; rfl }
  let D : J →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := J) (F' := ℝ) L
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := J) (F := ℝ) D

theorem patchOpen (m) : IsOpen (patch m) :=
  isOpen_ne_fun (entrySmooth _ _ _).continuous continuous_const

theorem testsSmooth (m) : ContDiffOn ℝ (⊤ : ℕ∞) (tests m) (patch m) := by
  have ha : ∀ p ∈ patch m, a m p ≠ 0 := fun _ h => h
  unfold a at ha
  unfold tests det H B C a b c d
  dsimp only
  fun_prop (disch := assumption)

def projection (l : Bool) : Four →L[ℝ] Three where
  toFun := triple l
  map_add' := by cases l <;> intros <;> rfl
  map_smul' := by cases l <;> intros <;> rfl
  cont := by unfold triple; cases l <;> simp <;> exact ⟨continuous_fst,by fun_prop,by fun_prop⟩

theorem openLaw : openType := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨m,hp,h⟩
  have hc := (testsSmooth m).continuousOn.continuousAt ((patchOpen m).mem_nhds hp)
  have he : ∀ᶠ q in 𝓝 p, ∀ l, triple l (tests m q) ≠ 0 := by
    apply eventually_all.mpr
    intro l
    exact ((projection l).continuous.continuousAt.comp hc).eventually_ne (h l)
  filter_upwards [(patchOpen m).mem_nhds hp,he] with q hq h'
  exact ⟨m,hq,h'⟩

theorem badOfIndependent (hi : SurfaceJets.independentType) : badType := by
  rintro m l p ⟨hp,_⟩
  have ho := (patchOpen m).mem_nhds hp
  have hg := (testsSmooth m).contDiffAt ho
  refine ⟨Three,inferInstance,inferInstance,inferInstance,by simp [Three, Module.finrank_prod],
    projection l ∘ tests m,⟨patch m,patchOpen m,hp,(projection l).contDiff.comp_contDiffOn (testsSmooth m)⟩,?_,?_⟩
  · rw [fderiv_comp _ (projection l).differentiableAt (hg.differentiableAt (by simp)),
      (projection l).fderiv]
    have h : Function.Surjective (projection l) := by
      rintro ⟨x,y,z⟩
      exact ⟨(x,y,z,z),by cases l <;> rfl⟩
    exact h.comp ((hi m).2.2 p hp)
  · filter_upwards [ho] with q hq
    exact and_iff_right hq


abbrev E := ModelData.Euclidean 2
def power (n : Fin 3) (L : E →L[ℝ] ℝ) (j : Fin 2) : J :=
  (0,0,fun k => ⟨((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (k.val+1)) ℝ).compContinuousLinearMap
    (fun _ => L)).smulRight (if k = n then axis j else 0), by
      intro σ w
      change (∏ i, L (w (σ i))) • (if k = n then axis j else 0) = (∏ i, L (w i)) • (if k = n then axis j else 0)
      rw [Equiv.prod_comp σ (fun i => L (w i))]⟩)

theorem entryPower (k w i n L j) :
    entry k w i (power n L j) =
      (∏ r, L (axis (w r))) * (if k = n then axis j else 0) i := rfl

theorem entryAdd (k w i p q) :
    entry k w i (p+q) = entry k w i p + entry k w i q := rfl
theorem entrySmul (k w i) (t : ℝ) (p : J) :
    entry k w i (t • p) = t * entry k w i p := rfl

def coord (i : Fin 2) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide
@[simp] theorem axis_self (i) : axis i i = 1 := Pi.single_eq_same _ _
@[simp] theorem axis_other (i) : axis i (other i) = 0 := Pi.single_eq_of_ne (other_ne i) _
@[simp] theorem other_axis (i) : axis (other i) i = 0 := Pi.single_eq_of_ne (other_ne i).symm _
@[simp] theorem coord_apply (i v) : coord i v = v i := rfl

def shift (m : Minor) (p : J) (u : Four) : J :=
  let x := coord m.2
  let y := coord (other m.2)
  let j := other m.1
  p + u.1 • power 0 y j + u.2.1 • power 1 y j +
    u.2.2.1 • power 1 (x+y) j + (-u.2.2.1) • power 1 x j + u.2.2.2 • power 2 y j

theorem shiftLaw (m : Minor) (p : J) (u : Four) (ha : a m p ≠ 0) :
    tests m (shift m p u) = tests m p +
      (u.1, u.2.1 + u.2.2.1 - 2*(b m p / a m p)*u.2.2.1,
       u.2.2.1 / a m p, u.2.2.2 - 3 * (u.2.2.1 / a m p) *
        H m.2 (other m.2) m.1 (b m p / a m p) p) := by
  unfold tests det H B C a b c d shift
  simp [entryAdd,entrySmul,entryPower,Fin.prod_univ_succ]
  unfold a at ha
  refine ⟨?_,?_,?_,?_⟩
  · field_simp; ring
  all_goals ring

def liftShift (m : Minor) (p : J) (v : Four) : Four :=
  (v.1, v.2.1 - v.2.2.1 * a m p + 2 * (b m p / a m p) * (v.2.2.1 * a m p),
    v.2.2.1 * a m p, v.2.2.2 + 3 * v.2.2.1 * H m.2 (other m.2) m.1 (b m p / a m p) p)

private theorem onto {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (r : Y → X) (p : X)
    (hg : DifferentiableAt ℝ g p) (hr : DifferentiableAt ℝ r 0)
    (h0 : r 0 = p) (he : ∀ v, g (r v) = g p + v) :
    Function.Surjective (fderiv ℝ g p) := by
  have h : HasFDerivAt (g ∘ r) (ContinuousLinearMap.id ℝ Y) 0 := by
    rw [show g ∘ r = fun x => g p + x from funext he]
    exact (hasFDerivAt_id (𝕜 := ℝ) (0 : Y)).const_add (g p)
  have eq := fderiv_comp (𝕜 := ℝ) 0 (show DifferentiableAt ℝ g (r 0) by rwa [h0]) hr
  rw [h.fderiv,h0] at eq
  exact fun v => ⟨fderiv ℝ r 0 v, DFunLike.congr_fun eq.symm v⟩

private theorem diffShift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p x y z w t : X) : Differentiable ℝ (fun u : Four =>
      p + u.1 • x + u.2.1 • y + u.2.2.1 • z + (-u.2.2.1) • w + u.2.2.2 • t) := by
  fun_prop

theorem independentLaw : SurfaceJets.independentType := by
  intro m
  refine ⟨patchOpen m, testsSmooth m,fun p hp => ?_⟩
  have ha : a m p ≠ 0 := hp
  apply onto (tests m) (shift m p ∘ liftShift m p) p
  · exact ((testsSmooth m).contDiffAt ((patchOpen m).mem_nhds hp)).differentiableAt (by simp)
  · have hs : Differentiable ℝ (shift m p) := diffShift p _ _ _ _ _
    have hl : Differentiable ℝ (liftShift m p) := by unfold liftShift; fun_prop
    exact (hs.comp hl) 0
  · simp [shift,liftShift]
  · intro v
    simp only [Function.comp_apply,shiftLaw m p _ ha,liftShift,mul_div_cancel_right₀ _ ha]
    congr 1
    ext <;> simp; ring

theorem badLaw : badType := badOfIndependent independentLaw

theorem axisSplit (v : E) (i : Fin 2) :
    v = v i • axis i + v (other i) • axis (other i) := by
  funext j
  have h : j = i ∨ j = other i := by fin_cases i <;> fin_cases j <;> decide
  rcases h with rfl|rfl <;> simp

def lin (p : J) : E →ₗ[ℝ] E := (linearPart (first p)).toLinearMap

theorem col (p : J) (i j : Fin 2) : lin p (axis j) i = entry 0 ![j] i p := by
  change (continuousMultilinearCurryFin1 ℝ E E (p.2.2 0).val) (axis j) i = _
  rw [continuousMultilinearCurryFin1_apply]
  have h : Fin.snoc (0 : Fin 0 → E) (axis j) = axis ∘ ![j] := by
    funext k
    fin_cases k
    simp
  rw [h]
  rfl

theorem existsMinor (p : J) (hp : rank (first p) ≠ 0) : ∃ m, p ∈ patch m := by
  by_contra! h
  have hz (j : Fin 2) : lin p (axis j) = 0 := by
    funext i
    rw [col]
    exact not_ne_iff.mp (h (i,j))
  have he : lin p = 0 := by
    apply LinearMap.ext
    intro v
    rw [axisSplit v 0,map_add,map_smul,map_smul,hz,hz]
    simp
  apply hp
  change Module.finrank ℝ (LinearMap.range (lin p)) = 0
  rw [he,LinearMap.range_zero]
  simp

theorem columnRank (L : E →ₗ[ℝ] E) (x : Fin 2) (hx : L (axis x) ≠ 0) :
    Module.finrank ℝ (LinearMap.range L) = 1 ↔
      ∃ t : ℝ, t • L (axis x) = L (axis (other x)) := by
  let v : LinearMap.range L := ⟨_,axis x,rfl⟩
  have hv : v ≠ 0 := fun h => hx (congrArg Subtype.val h)
  rw [finrank_eq_one_iff_of_nonzero v hv]
  constructor
  · intro h
    let w : LinearMap.range L := ⟨_,axis (other x),rfl⟩
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
      (show w ∈ Submodule.span ℝ {v} by rw [h]; trivial)
    exact ⟨t,congrArg Subtype.val ht⟩
  · rintro ⟨t,ht⟩
    apply top_unique
    rintro ⟨_,w,rfl⟩ _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨w x + w (other x) * t,Subtype.ext ?_⟩
    change (w x + w (other x) * t) • L (axis x) = L w
    rw [add_smul,mul_smul,ht,← map_smul,← map_smul,← map_add,← axisSplit]

theorem rankTest (m : Minor) (p : J) (hp : p ∈ patch m) :
    rank (first p) = 1 ↔ (tests m p).1 = 0 := by
  have ha : lin p (axis m.2) m.1 ≠ 0 := by rw [col]; exact hp
  have hx : lin p (axis m.2) ≠ 0 := fun h => ha (congrFun h m.1)
  change Module.finrank ℝ (LinearMap.range (lin p)) = 1 ↔ det m p / a m p = 0
  rw [columnRank _ _ hx,div_eq_zero_iff,or_iff_left (show a m p ≠ 0 from hp)]
  unfold det a b c d
  simp only [← col]
  constructor
  · rintro ⟨t,h⟩
    rw [← h]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro h
    refine ⟨lin p (axis (other m.2)) m.1 / lin p (axis m.2) m.1,?_⟩
    funext i
    have hi : i = m.1 ∨ i = other m.1 := by
      generalize m.1 = j
      fin_cases i <;> fin_cases j <;> decide
    simp only [Pi.smul_apply,smul_eq_mul]
    rcases hi with rfl|rfl
    · exact div_mul_cancel₀ _ ha
    · rw [div_mul_eq_mul_div,div_eq_iff ha,mul_comm _ (lin p (axis m.2) m.1)]
      exact (sub_eq_zero.mp h).symm

def Pass (m : Minor) (p : J) := ∀ l, triple l (tests m p) ≠ 0
def OK (h b c : ℝ) := h ≠ 0 ∨ (b ≠ 0 ∧ c ≠ 0)

theorem passIff (m : Minor) (p : J) (h : (tests m p).1 = 0) :
    Pass m p ↔ OK (tests m p).2.1 (tests m p).2.2.1 (tests m p).2.2.2 := by
  unfold Pass OK
  rw [Bool.forall_bool]
  simp [triple,h,Prod.ext_iff]
  tauto

theorem scaleOK {h b c h' b' c' r s t : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hh : h' = r*h) (hb : h = 0 → b' = s*b) (hc : h = 0 → c' = t*c) :
    OK h b c ↔ OK h' b' c' := by
  by_cases hz : h = 0
  · simp [OK,hh,hb hz,hc hz,hz,hs,ht]
  · simp [OK,hh,hr,hz]

@[simp] theorem other_twice (i : Fin 2) : other (other i) = i := by fin_cases i <;> decide

theorem flipRow {A B C D : ℝ} (ha : A ≠ 0) (hc : C ≠ 0) (_h : A*D - B*C = 0)
    (H₁ H₂ B₁ B₂ C₁ C₂ : ℝ) :
    OK (H₂-C/A*H₁) ((B₂-C/A*B₁)/A) (C₂-C/A*C₁-3*((B₂-C/A*B₁)/A)*H₁) ↔
    OK (H₁-A/C*H₂) ((B₁-A/C*B₂)/C) (C₁-A/C*C₂-3*((B₁-A/C*B₂)/C)*H₂) := by
  apply scaleOK (r := -(A/C)) (s := -(A/C)^2) (t := -(A/C)) (by simp [ha,hc]) (by simp [ha,hc]) (by simp [ha,hc])
  · field_simp; ring
  · intro; field_simp; ring
  · intro e
    rw [sub_eq_zero.mp e]
    field_simp
    ring

theorem row (i x : Fin 2) (p : J) (ha : a (i,x) p ≠ 0) (hc : c (i,x) p ≠ 0)
    (hr : rank (first p) = 1) :
    Pass (i,x) p ↔ Pass (other i,x) p := by
  have hd := (rankTest (i,x) p ha).mp hr
  rw [passIff _ _ hd,passIff _ _ ((rankTest _ _ hc).mp hr)]
  have he := (div_eq_zero_iff.mp (show det (i,x) p / a (i,x) p = 0 from hd)).resolve_right ha
  have eq : d (i,x) p / c (i,x) p = b (i,x) p / a (i,x) p := by
    rw [div_eq_div_iff hc ha,mul_comm]
    exact sub_eq_zero.mp he
  unfold tests
  simp only [a,b,c,d,other_twice] at ha hc eq ⊢
  rw [eq]
  exact flipRow ha hc he _ _ _ _ _ _

theorem reverseEntry (k w i p) : entry k (w ∘ Fin.revPerm) i p = entry k w i p :=
  congrFun ((p.2.2 k).property Fin.revPerm (axis ∘ w)) i

theorem flipH (x y i : Fin 2) (p : J) {t : ℝ} (ht : t ≠ 0) :
    H y x i t⁻¹ p = H x y i t p / t^2 ∧
    B y x i t⁻¹ p = -B x y i t p - H x y i t p / t ∧
    C y x i t⁻¹ p = -C x y i t p / t^3 := by
  have e : ![y,x] = ![x,y] ∘ Fin.revPerm := by funext j; fin_cases j <;> rfl
  have f : ![y,x,x] = ![x,x,y] ∘ Fin.revPerm := by funext j; fin_cases j <;> rfl
  have g : ![y,y,x] = ![x,y,y] ∘ Fin.revPerm := by funext j; fin_cases j <;> rfl
  unfold H B C
  have e1 : entry 1 ![y,x] i p = entry 1 ![x,y] i p := (congrArg (fun w => entry 1 w i p) e).trans (reverseEntry 1 ![x,y] i p)
  have e2 : entry 2 ![y,x,x] i p = entry 2 ![x,x,y] i p := (congrArg (fun w => entry 2 w i p) f).trans (reverseEntry 2 ![x,x,y] i p)
  have e3 : entry 2 ![y,y,x] i p = entry 2 ![x,y,y] i p := (congrArg (fun w => entry 2 w i p) g).trans (reverseEntry 2 ![x,y,y] i p)
  rw [e1,e2,e3]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem flipColumn {A t : ℝ} (ha : A ≠ 0) (ht : t ≠ 0)
    (s H₁ H₂ B₁ B₂ C₁ C₂ : ℝ) :
    OK (H₂-s*H₁) ((B₂-s*B₁)/A) (C₂-s*C₁-3*((B₂-s*B₁)/A)*H₁) ↔
    OK (H₂/t^2-s*(H₁/t^2)) ((-B₂-H₂/t-s*(-B₁-H₁/t))/(t*A))
       (-C₂/t^3-s*(-C₁/t^3)-3*((-B₂-H₂/t-s*(-B₁-H₁/t))/(t*A))*(H₁/t^2)) := by
  apply scaleOK (r := 1/t^2) (s := -(1/t)) (t := -(1/t^3)) (by simp [ht]) (by simp [ht]) (by simp [ht])
  · ring
  all_goals
    intro h
    rw [sub_eq_zero.mp h]
    field_simp
    ring

theorem column (i x : Fin 2) (p : J) (ha : a (i,x) p ≠ 0) (hb : b (i,x) p ≠ 0)
    (hr : rank (first p) = 1) :
    Pass (i,x) p ↔ Pass (i,other x) p := by
  have hd := (rankTest (i,x) p ha).mp hr
  rw [passIff _ _ hd,passIff _ _ ((rankTest _ _ hb).mp hr)]
  have he := (div_eq_zero_iff.mp (show det (i,x) p / a (i,x) p = 0 from hd)).resolve_right ha
  have eq : d (i,x) p / b (i,x) p = c (i,x) p / a (i,x) p := by
    rw [div_eq_div_iff hb ha,mul_comm,mul_comm (c (i,x) p)]
    exact sub_eq_zero.mp he
  have inv : a (i,x) p / b (i,x) p = (b (i,x) p / a (i,x) p)⁻¹ := by rw [inv_div]
  have ht := div_ne_zero hb ha
  obtain ⟨h₁,b₁,c₁⟩ := flipH x (other x) i p ht
  obtain ⟨h₂,b₂,c₂⟩ := flipH x (other x) (other i) p ht
  have h := flipColumn ha ht (c (i,x) p / a (i,x) p) (H x (other x) i (b (i,x) p / a (i,x) p) p)
    (H x (other x) (other i) (b (i,x) p / a (i,x) p) p) (B x (other x) i (b (i,x) p / a (i,x) p) p) (B x (other x) (other i) (b (i,x) p / a (i,x) p) p)
    (C x (other x) i (b (i,x) p / a (i,x) p) p) (C x (other x) (other i) (b (i,x) p / a (i,x) p) p)
  rw [div_mul_cancel₀ _ ha] at h
  unfold tests
  simp only [a,b,c,d,other_twice] at inv eq h₁ b₁ c₁ h₂ b₂ c₂ ⊢
  rw [eq,inv, h₁,b₁,c₁,h₂,b₂,c₂]
  exact h

theorem overlap (m n : Minor) (p : J) (hm : p ∈ patch m) (hn : p ∈ patch n)
    (hr : rank (first p) = 1) : Pass m p ↔ Pass n p := by
  obtain ⟨i,x⟩ := m
  obtain ⟨j,y⟩ := n
  have hi : j = i ∨ j = other i := by fin_cases i <;> fin_cases j <;> decide
  have hx : y = x ∨ y = other x := by fin_cases x <;> fin_cases y <;> decide
  rcases hi with rfl|rfl <;> rcases hx with rfl|rfl
  · rfl
  · exact column _ _ _ hm hn hr
  · exact row _ _ _ hm hn hr
  · have he : det (i,x) p / a (i,x) p = 0 := (rankTest _ _ hm).mp hr
    have h := sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hm)
    have hb : b (i,x) p ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at h
      exact mul_ne_zero (show a (i,x) p ≠ 0 from hm) (show d (i,x) p ≠ 0 from hn) h
    exact (column _ _ _ hm hb hr).trans (row _ _ _ hb hn hr)

theorem minorLaw : minorType := by
  refine ⟨existsMinor,fun m p hp => ⟨rankTest m p hp,?_⟩⟩
  constructor
  · rintro ⟨n,hn,hn'⟩ l ⟨_,he⟩
    have hr := (rankTest m p hp).mpr (congrArg Prod.fst he)
    exact ((overlap m n p hp hn hr).mpr hn') l he
  · exact fun h => ⟨m,hp,fun l e => h l ⟨hp,e⟩⟩
open DJetAtlas

local notation "D" => fderiv ℝ
variable {f g : E → E} {x : E}

theorem d2 (hf : Local f x) (hg : Local g (f x)) (v w : E) :
    D (D (g ∘ f)) x v w =
    D g (f x) (D (D f) x v w) + D (D g) (f x) (D f x v) (D f x w) := by
  have h : D (g ∘ f) =ᶠ[𝓝 x] fun y => ((D g ∘ f) y).comp (D f y) := by
    filter_upwards [hf.eventually,hf.atPoint.continuousAt.eventually hg.eventually] with y hy hz
    exact fderiv_comp y (hz.atPoint.differentiableAt (by simp)) (hy.atPoint.differentiableAt (by simp))
  have h₁ := hf.atPoint.differentiableAt (by simp)
  have h₂ := (hf.atPoint.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h₃ := (hg.atPoint.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [h.fderiv_eq, fderiv_clm_comp (h₃.comp x h₁) h₂, fderiv_comp _ h₃ h₁]
  rfl

theorem hasD (hf : Local f x) : HasFDerivAt f (D f x) x :=
  (hf.atPoint.differentiableAt (by simp)).hasFDerivAt

theorem hasDD (hf : Local f x) : HasFDerivAt (D f) (D (D f) x) x :=
  ((hf.atPoint.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt

theorem hasDDD (hf : Local f x) : HasFDerivAt (D (D f)) (D (D (D f)) x) x :=
  (((hf.atPoint.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by simp)).hasFDerivAt

theorem d3 (hf : Local f x) (hg : Local g (f x)) (v : E) :
    D (D (D (g ∘ f))) x v v v =
    D g (f x) (D (D (D f)) x v v v) +
    (3 : ℝ) • D (D g) (f x) (D f x v) (D (D f) x v v) +
    D (D (D g)) (f x) (D f x v) (D f x v) (D f x v) := by
  have hv := hasFDerivAt_const (𝕜 := ℝ) (x := x) v
  have hu := (hasDD hf).clm_apply hv
  have hw := ((hasDDD hf).clm_apply hv).clm_apply hv
  have h₁ := ((hasDD hg).comp x (hasD hf)).clm_apply hw
  have hm := HasFDerivAt.comp (g := D (D g)) (f := f) (𝕜 := ℝ) (G := E →L[ℝ] E →L[ℝ] E) x (hasDDD hg) (hasD hf)
  have hn := hm.clm_apply hu
  have h₂ := hn.clm_apply hu
  have h := ((hasDDD (hg.compose hf)).clm_apply hv).clm_apply hv
  have he := h.unique ((h₁.add h₂).congr_of_eventuallyEq (by
    filter_upwards [hf.eventually,hf.atPoint.continuousAt.eventually hg.eventually] with y hy hz
    exact d2 hy hz v v))
  have hh := DFunLike.congr_fun he v
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add,
    Function.comp_apply] at hh
  rw [hh,(hg.atPoint.isSymmSndFDerivAt (by simp)).eq (D (D f) x v v) (D f x v)]
  module

def Fails (f : E → E) (x : E) : Prop :=
  ∃ v : E, v ≠ 0 ∧ D f x v = 0 ∧
    ((∀ w, ∃ u, D f x u = D (D f) x v w) ∨
      ∃ a b, D f x a + D (D f) x v v = 0 ∧
        D f x b = D (D (D f)) x v v v + (3 : ℝ) • D (D f) x v a)

theorem postFails (hf : Local f x) (hg : Local g (f x)) (h : Fails f x) :
    Fails (g ∘ f) x := by
  obtain ⟨v,hv,hk,h⟩ := h
  have he := fderiv_comp x (hasD hg).differentiableAt (hasD hf).differentiableAt
  refine ⟨v,hv,by simp [he,hk],?_⟩
  rcases h with h | ⟨a,b,ha,hb⟩
  · left
    intro w
    obtain ⟨u,hu⟩ := h w
    exact ⟨u,by simp [d2 hf hg,he,hk,hu]⟩
  · right
    refine ⟨a,b,?_,?_⟩
    · simp only [d2 hf hg,he,hk,map_zero,add_zero,
        ContinuousLinearMap.comp_apply,← map_add,ha]
    · simp [d2 hf hg,d3 hf hg,he,hk,hb]

theorem preFails (hf : Local f x) (hg : Local g (f x)) (hs : Function.Surjective (D f x))
    (h : Fails g (f x)) : Fails (g ∘ f) x := by
  obtain ⟨v,hv,hk,h⟩ := h
  obtain ⟨w,rfl⟩ := hs v
  have he := fderiv_comp x (hasD hg).differentiableAt (hasD hf).differentiableAt
  refine ⟨w,fun e => hv (by rw [e,map_zero]),by rw [he]; exact hk,?_⟩
  rcases h with h | ⟨a,b,ha,hb⟩
  · left
    intro z
    obtain ⟨u,hu⟩ := h (D f x z)
    obtain ⟨y,hy⟩ := hs (D (D f) x w z + u)
    exact ⟨y,by rw [he,ContinuousLinearMap.comp_apply,hy,map_add,hu,d2 hf hg]⟩
  · right
    obtain ⟨u,hu⟩ := hs (a - D (D f) x w w)
    obtain ⟨z,hz⟩ := hs (D (D (D f)) x w w w + (3 : ℝ) • D (D f) x w u + b)
    refine ⟨u,z,?_,?_⟩
    · rw [he,ContinuousLinearMap.comp_apply,hu,map_sub,d2 hf hg,← add_assoc,sub_add_cancel,ha]
    · rw [he,ContinuousLinearMap.comp_apply,hz,map_add,map_add,map_smul,hb,d3 hf hg,d2 hf hg,
        hu,map_sub]
      module

theorem frameFails (e k : E) (N A : E →ₗ[ℝ] ℝ)
    (hk : k ≠ 0) (he : D f x e ≠ 0) (hl : D f x k = 0)
    (span : ∀ v : E, ∃ r t : ℝ, v = r • e + t • k)
    (hn : ∀ z, N z = 0 ↔ A z • D f x e = z) (na : ∀ u, N (D f x u) = 0) :
    Fails f x ↔ ¬ OK (N (D (D f) x k k)) (N (D (D f) x k e))
      (N (D (D (D f)) x k k k) - 3*A (D (D f) x k k)*N (D (D f) x k e)) := by
  let L := D f x
  let Q := D (D f) x
  let R := D (D (D f)) x
  change Fails f x ↔ ¬ OK (N (Q k k)) (N (Q k e)) (N (R k k k) - 3*A (Q k k)*N (Q k e))
  have range (z : E) (h : N z = 0) : ∃ u, L u = z := ⟨A z • e,by rw [map_smul]; exact (hn z).mp h⟩
  have kill (r : ℝ) (h : r • L e = 0) : r = 0 := (smul_eq_zero.mp h).resolve_right he
  change L k = 0 at hl
  unfold OK
  push Not
  constructor
  · rintro ⟨v,hv,hv0,h⟩
    obtain ⟨r,t,rfl⟩ := span v
    change L _ = 0 at hv0
    rw [map_add,map_smul,map_smul,hl,smul_zero,add_zero] at hv0
    obtain rfl := kill r hv0
    simp only [zero_smul,zero_add] at h hv
    have ht : t ≠ 0 := fun hz => hv (by simp [hz])
    rcases h with h | ⟨a,b,ha,hb⟩
    · have H (w : E) : N (Q k w) = 0 := by
        obtain ⟨u,hu⟩ := h w
        have eq := na u
        rw [hu] at eq
        change N (Q (t • k) w) = 0 at eq
        simp [map_smul,ht] at eq
        exact eq
      exact ⟨H k,fun h' => (h' (H e)).elim⟩
    · change L a + Q (t • k) (t • k) = 0 at ha
      change L b = R (t • k) (t • k) (t • k) + (3 : ℝ) • Q (t • k) a at hb
      have hq : N (Q k k) = 0 := by
        have hh := congrArg N ha
        change N (D f x a + Q (t • k) (t • k)) = N 0 at hh
        simpa [na,ht] using hh
      refine ⟨hq,fun _ => ?_⟩
      obtain ⟨r,s,rfl⟩ := span a
      rw [map_add,map_smul,map_smul,hl,smul_zero,add_zero,map_smul,
        map_smul,smul_apply,show Q k k = A (Q k k) • L e from ((hn _).mp hq).symm,
        smul_smul,smul_smul,← add_smul] at ha
      have hr := eq_neg_of_add_eq_zero_left (kill _ ha)
      have hh : N (L b) = 0 := na b
      rw [hb] at hh
      simp [hq,hr] at hh
      apply (mul_eq_zero.mp (show t^3 * (N (R k k k) - 3*A (Q k k)*N (Q k e)) = 0 by
        convert hh using 1; ring)).resolve_left (pow_ne_zero _ ht)
  · rintro ⟨hq,h⟩
    refine ⟨k,hk,hl,?_⟩
    by_cases hb : N (Q k e) = 0
    · left
      intro w
      obtain ⟨r,t,rfl⟩ := span w
      apply range
      change N (Q k _) = 0
      simp [hb,hq]
    · right
      have hc := h hb
      let a := -(A (Q k k)) • e
      have ha : L a + Q k k = 0 := by
        unfold a
        rw [map_smul,neg_smul,show A (Q k k) • L e = Q k k from (hn _).mp hq,neg_add_cancel]
      obtain ⟨b,hb'⟩ := range (R k k k + (3 : ℝ) • Q k a) (by
        simp [a]
        convert hc using 1; ring)
      exact ⟨a,b,ha,hb'⟩

def Represents (p : J) (f : E → E) (x : E) : Prop :=
  ∀ i : Fin 3, (p.2.2 i).val = iteratedFDeriv ℝ (i.val+1) f x

variable {p : J}
theorem one (h : Represents p f x) (u i : Fin 2) :
    D f x (axis u) i = entry 0 ![u] i p := by
  unfold entry
  rw [h]
  change _ = iteratedFDeriv ℝ 1 f x _ i
  rw [iteratedFDeriv_one_apply]
  rfl

theorem two (h : Represents p f x) (u v i : Fin 2) :
    D (D f) x (axis u) (axis v) i = entry 1 ![u,v] i p := by
  unfold entry
  rw [h]
  change _ = iteratedFDeriv ℝ (1+1) f x _ i
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply]
  rfl

theorem three (h : Represents p f x) (u v w i : Fin 2) :
    D (D (D f)) x (axis u) (axis v) (axis w) i = entry 2 ![u,v,w] i p := by
  unfold entry
  rw [h]
  change _ = iteratedFDeriv ℝ (2+1) f x _ i
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply]
  rfl

def dir (u v : Fin 2) (t : ℝ) : E := axis v - t • axis u
theorem expanded (h : Represents p f x) (hf : Local f x) (u v i : Fin 2) (t : ℝ) :
    D (D f) x (dir u v t) (dir u v t) i = H u v i t p ∧
    D (D f) x (dir u v t) (axis u) i = B u v i t p ∧
    D (D (D f)) x (dir u v t) (dir u v t) (dir u v t) i = C u v i t p := by
  have e := (hf.atPoint.isSymmSndFDerivAt (by simp)).eq (axis v) (axis u)
  have hf' := hf.atPoint.fderiv_right (m := 2) (by simp)
  have e' := (hf'.isSymmSndFDerivAt (by simp)).eq (axis v) (axis u)
  have e'' (w : E) : D (D (D f)) x w (axis v) (axis u) =
      D (D (D f)) x w (axis u) (axis v) := by
    have eq : (fun y => D (D f) y (axis v) (axis u)) =ᶠ[𝓝 x]
        fun y => D (D f) y (axis u) (axis v) := by
      filter_upwards [hf.eventually] with y hy
      exact (hy.atPoint.isSymmSndFDerivAt (by simp)).eq _ _
    have hv := hasFDerivAt_const (𝕜 := ℝ) (x := x) (axis v)
    have hu := hasFDerivAt_const (𝕜 := ℝ) (x := x) (axis u)
    have z := (((hasDDD hf).clm_apply hv).clm_apply hu).unique
      ((((hasDDD hf).clm_apply hu).clm_apply hv).congr_of_eventuallyEq eq)
    simpa using DFunLike.congr_fun z w
  unfold dir H B C
  simp only [map_sub,map_smul,sub_apply,smul_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp only [e,e',e'']
  simp only [two h,three h]
  refine ⟨?_,trivial,?_⟩ <;> ring

theorem frameSpan (u : Fin 2) (t : ℝ) (v : E) :
    ∃ r s : ℝ, v = r • axis u + s • dir u (other u) t := by
  refine ⟨v u + v (other u)*t,v (other u),?_⟩
  unfold dir
  rw [add_smul,smul_sub,smul_smul,add_assoc,add_sub_cancel]
  exact axisSplit v u

theorem scalarOK {A : ℝ} (ha : A ≠ 0) (h b c d : ℝ) :
    OK h b (c - 3*(d/A)*b) ↔ OK h (b/A) (c - 3*(b/A)*d) := by
  rw [show 3*(d/A)*b = 3*(b/A)*d by ring]
  simp [OK,ha]

theorem bridge (h : Represents p f x) (hf : Local f x) (m : Minor) (hp : p ∈ patch m)
    (hr : rank (first p) = 1) : Fails f x ↔ ¬ Pass m p := by
  have ha : a m p ≠ 0 := hp
  have hd := (rankTest m p hp).mp hr
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp
    (show det m p / a m p = 0 from hd)).resolve_right ha)
  let t := b m p / a m p
  let k := dir m.2 (other m.2) t
  let e := axis m.2
  have la : D f x e m.1 = a m p := one h _ _
  have lc : D f x e (other m.1) = c m p := one h _ _
  have hk : k ≠ 0 := by
    intro eq
    have hh := congrFun eq (other m.2)
    simp [k,dir] at hh
  have le : D f x e ≠ 0 := fun hh => ha (la.symm.trans (congrFun hh _))
  have lk : D f x k = 0 := by
    change D f x (axis (other m.2) - t • e) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    funext j
    have hj : j = m.1 ∨ j = other m.1 := by
      generalize m.1 = i
      fin_cases i <;> fin_cases j <;> decide
    simp only [Pi.smul_apply,smul_eq_mul]
    rcases hj with rfl|rfl
    · rw [la,one h]; exact (div_mul_cancel₀ _ ha).symm
    · rw [lc,one h]
      change d m p = b m p / a m p * c m p
      rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm]
      exact he
  let N : E →ₗ[ℝ] ℝ := (coord (other m.1)).toLinearMap - (c m p/a m p) • (coord m.1).toLinearMap
  let A : E →ₗ[ℝ] ℝ := (a m p)⁻¹ • (coord m.1).toLinearMap
  have n (z : E) : N z = z (other m.1) - (c m p/a m p)*z m.1 := rfl
  have aa (z : E) : A z = z m.1 / a m p := by
    change (a m p)⁻¹ * z m.1 = _
    rw [div_eq_inv_mul]
  have hn (z : E) : N z = 0 ↔ A z • D f x e = z := by
    rw [aa,n,sub_eq_zero]
    constructor
    · intro hz
      funext j
      have hj : j = m.1 ∨ j = other m.1 := by
        generalize m.1 = i
        fin_cases i <;> fin_cases j <;> decide
      simp only [Pi.smul_apply,smul_eq_mul]
      rcases hj with rfl|rfl
      · rw [la,div_mul_cancel₀ _ ha]
      · rw [lc,hz]; ring
    · intro hz
      have hh := congrFun hz (other m.1)
      simp only [Pi.smul_apply,smul_eq_mul,lc] at hh
      rw [← hh]; ring
  have na (v : E) : N (D f x v) = 0 := by
    obtain ⟨r,s,hv⟩ := frameSpan m.2 t v
    have ne : N (D f x e) = 0 := by rw [n,la,lc,div_mul_cancel₀ _ ha,sub_self]
    change v = r • e + s • k at hv
    rw [hv,map_add,map_smul,map_smul,lk,smul_zero,add_zero,map_smul,ne,smul_zero]
  rw [frameFails e k N A hk le lk (frameSpan m.2 t) hn na,passIff _ _ hd]
  obtain ⟨h₁,b₁,c₁⟩ := expanded h hf m.2 (other m.2) m.1 t
  obtain ⟨h₂,b₂,c₂⟩ := expanded h hf m.2 (other m.2) (other m.1) t
  unfold k e
  simp only [n,aa,h₁,h₂,b₁,b₂,c₁,c₂]
  rw [scalarOK ha]
  rfl

section Manifolds
variable {α β : ModelKind} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold 2 α M} {T : Manifold 2 β N}

theorem ontoChange (hS : IsBoundaryless S) (c e : Chart S) {z : M}
    (hc : z ∈ c.val.source) (he : z ∈ e.val.source)
    {H : E → E} (hH : ChartExtension e.val c.val id z H) :
    Function.Surjective (D H (e.val z).val) := by
  obtain ⟨K,hK⟩ := transition c e hc he
  have eq : K (c.val z).val = (e.val z).val := (unpack hK).2.eq_of_nhds
  have hi : H ∘ K =ᶠ[𝓝 (c.val z).val] id := by
    rw [← coord_nhds hS c hc]
    exact (unpack (chain continuousAt_id hK hH)).2
  have hl : Local H (K (c.val z).val) := by rw [eq]; exact (unpack hH).1
  have hh := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hasD hl).differentiableAt (hasD (unpack hK).1).differentiableAt,
    eq,fderiv_id] at hh
  exact fun w => ⟨D K (c.val z).val w, DFunLike.congr_fun hh w⟩

theorem transferFails (hS : IsBoundaryless S) (z : Jet S T 3) (i j : Index S T)
    (p q : J) (hp : HasJetCoordinates i.1.val i.2.val z p)
    (hq : HasJetCoordinates j.1.val j.2.val z q)
    (hr : rank (first p) = 1) (hs : rank (first q) = 1)
    (m n : Minor) (hm : p ∈ patch m) (hn : q ∈ patch n) (h : ¬ Pass m p) :
    ¬ Pass n q := by
  obtain ⟨y,z⟩ := z
  induction z using Quotient.inductionOn with
  | _ r =>
    obtain ⟨H,hH⟩ := transition j.1 i.1 hq.2.2.1 hp.2.2.1
    obtain ⟨G,hG⟩ := extension r i.1 i.2 hp.2.2.1 hp.2.2.2.1
    obtain ⟨K,hK⟩ := transition i.2 j.2 (x := r.val y) hp.2.2.2.1 hq.2.2.2.1
    have hc := chain continuousAt_id hH hG
    have ht := chain (r.property.1.comp continuousAt_id) hc hK
    have rep : Represents p G (i.1.val y).val := fun l =>
      (hp.2.2.2.2.2.2 r rfl l).trans (deriv_eq hS i.1 hp.2.2.1 hG _)
    have rep' : Represents q (K ∘ G ∘ H) (j.1.val y).val := fun l =>
      (hq.2.2.2.2.2.2 r rfl l).trans (deriv_eq hS j.1 hq.2.2.1 ht _)
    have h₁ : H (j.1.val y).val = (i.1.val y).val := (unpack hH).2.eq_of_nhds
    have h₂ : (G ∘ H) (j.1.val y).val = (i.2.val (r.val y)).val := (unpack hc).2.eq_of_nhds
    have fail := (bridge rep (unpack hG).1 m hm hr).mpr h
    apply (bridge rep' (unpack ht).1 n hn hs).mp
    apply postFails (unpack hc).1 (by rw [h₂]; exact (unpack hK).1)
    apply preFails (unpack hH).1 (by rw [h₁]; exact (unpack hG).1)
      (ontoChange hS i.1 j.1 hp.2.2.1 hq.2.2.1 hH)
    rwa [h₁]

theorem rankCharts (hS : IsBoundaryless S) (z : Jet S T 3) (i j : Index S T)
    (p q : J) (hp : HasJetCoordinates i.1.val i.2.val z p)
    (hq : HasJetCoordinates j.1.val j.2.val z q) : rank (first p) = rank (first q) := by
  obtain ⟨π,_,hπ⟩ := truncationLaw S T (k := 1) (r := 3) (by decide)
  have h₁ := hπ i.1 i.2 z p hp
  have h₂ := hπ j.1 j.2 z q hq
  exact le_antisymm (rank_le hS h₂ h₁) (rank_le hS h₁ h₂)

theorem nonzeroRank (m : Minor) (p : J) (hp : p ∈ patch m) :
    rank (first p) ≠ 0 := by
  have hn : lin p (axis m.2) m.1 ≠ 0 := by rw [col]; exact hp
  let v : LinearMap.range (lin p) := ⟨_,axis m.2,rfl⟩
  have hv : v ≠ 0 := fun h => hn (congrFun (congrArg Subtype.val h) m.1)
  let : Nontrivial (LinearMap.range (lin p)) := ⟨v,0,hv⟩
  exact (Module.finrank_pos (R := ℝ) (M := LinearMap.range (lin p))).ne'

theorem goodCharts (hS : IsBoundaryless S) (z : Jet S T 3) (i j : Index S T)
    (p q : J) (hp : HasJetCoordinates i.1.val i.2.val z p)
    (hq : HasJetCoordinates j.1.val j.2.val z q) : p ∈ good → q ∈ good := by
  rintro ⟨m,hm,h⟩
  have eq := rankCharts hS z i j p q hp hq
  obtain ⟨n,hn⟩ := existsMinor q (eq ▸ nonzeroRank m p hm)
  refine ⟨n,hn,fun l he => ?_⟩
  have hs := (rankTest n q hn).mpr (congrArg Prod.fst he)
  exact transferFails hS z j i q p hq hp hs (eq.trans hs) n m hn hm (fun hh => hh l he) h

theorem invariantLaw : invariantType.{u,v} := by
  intro α β M N _ _ S T hS _ z i j p q hp hq
  exact ⟨goodCharts hS z i j p q hp hq,goodCharts hS z j i q p hq hp⟩

end Manifolds

/-- First coordinate of the new source is the pivot output.
The second coordinate retains the complementary source variable. -/
def flatten (m : Minor) (f : E → E) (z : E) : E :=
  f z m.1 • axis 0 + z (other m.2) • axis 1

def send (i j : Fin 2) : E →L[ℝ] E := (coord i).smulRight (axis j)

theorem flatDerivs (m : Minor) (hf : Local f x) :
    D (flatten m f) x = (send m.1 0).comp (D f x) + send (other m.2) 1 ∧
    (∀ v w, D (D (flatten m f)) x v w = (D (D f) x v w m.1) • axis 0) ∧
    ∀ v w z, D (D (D (flatten m f))) x v w z = (D (D (D f)) x v w z m.1) • axis 0 := by
  let P := send m.1 0
  let Q := send (other m.2) 1
  let U := ContinuousLinearMap.compL ℝ E E E P
  let V := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E) U
  have h₁ : D (flatten m f) =ᶠ[𝓝 x] fun z => U (D f z) + Q := by
    filter_upwards [hf.eventually] with z hz
    exact (((P.hasFDerivAt).comp z (hasD hz)).add Q.hasFDerivAt).fderiv
  have h₂ : D (D (flatten m f)) =ᶠ[𝓝 x] V ∘ D (D f) := by
    filter_upwards [hf.eventually,h₁.eventuallyEq_nhds] with z hz he
    rw [he.fderiv_eq]
    exact ((U.hasFDerivAt.comp z (hasDD hz)).add_const Q).fderiv
  refine ⟨h₁.eq_of_nhds,fun v w => ?_,fun v w z => ?_⟩
  · rw [h₂.eq_of_nhds]; rfl
  · rw [h₂.fderiv_eq,(HasFDerivAt.comp (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] E) (G := E →L[ℝ] E →L[ℝ] E) (f := D (D f)) (g := V) x (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E) (F := E →L[ℝ] E →L[ℝ] E) V) (hasDDD hf)).fderiv]; rfl

theorem localFlat (m : Minor) (hf : Local f x) : Local (flatten m f) x := by
  obtain ⟨U,ho,hx,hf⟩ := hf
  refine ⟨U,ho,hx,?_⟩
  exact ((send m.1 0).contDiff.comp_contDiffOn hf).add (send (other m.2) 1).contDiff.contDiffOn

theorem flatFrame (m : Minor) (h : Represents p f x) (hf : Local f x) (ha : a m p ≠ 0) :
    D (flatten m f) x (axis m.2) = a m p • axis 0 ∧
    D (flatten m f) x (dir m.2 (other m.2) (b m p/a m p)) = axis 1 := by
  rw [(flatDerivs m hf).1]
  have eq (w : E) : ((send m.1 0).comp (D f x) + send (other m.2) 1) w =
      D f x w m.1 • axis 0 + w (other m.2) • axis 1 := rfl
  constructor
  · rw [eq,one h,axis_other,zero_smul,add_zero]; rfl
  · rw [eq]
    simp only [dir,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,one h,axis_self,
      axis_other,smul_eq_mul,mul_zero,sub_zero,one_smul]
    change (b m p - b m p/a m p * a m p) • axis 0 + axis 1 = _
    rw [div_mul_cancel₀ _ ha,sub_self,zero_smul,zero_add]

theorem reducedTests (m : Minor) (h : Represents p f x) (hf : Local f x) (ha : a m p ≠ 0)
    (hg : Local g (flatten m f x)) (he : f =ᶠ[𝓝 x] g ∘ flatten m f) :
    let y := flatten m f x
    let j := other m.1
    tests m p = (D g y (axis 1) j, D (D g) y (axis 1) (axis 1) j,
      D (D g) y (axis 1) (axis 0) j, D (D (D g)) y (axis 1) (axis 1) (axis 1) j) := by
  let F := flatten m f
  let y := F x
  let j := other m.1
  let e := axis m.2
  let t := b m p/a m p
  let k := dir m.2 (other m.2) t
  obtain ⟨hx,hy⟩ := flatFrame m h hf ha
  obtain ⟨_,q,r⟩ := flatDerivs m hf
  have hF := localFlat m hf
  have l (w : E) : D f x w = D g y (D F x w) := by
    rw [he.fderiv_eq,fderiv_comp x (hasD hg).differentiableAt (hasD hF).differentiableAt]
    rfl
  have l₁ : D g y (axis 0) j = c m p/a m p := by
    have z := congrFun (l (axis m.2)) j
    unfold F at z
    rw [hx,map_smul,Pi.smul_apply,smul_eq_mul,one h] at z
    rw [eq_div_iff ha,mul_comm]
    exact z.symm
  have l₂ : D g y (axis 1) j = det m p/a m p := by
    have z := congrFun (l k) j
    unfold F k t at z
    rw [hy] at z
    rw [← z]
    simp only [dir,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one h]
    change d m p - b m p / a m p * c m p = det m p / a m p
    unfold det
    field_simp
  have z₂ (w : E) : D (D f) x k w j = D (D f) x k w m.1 * (c m p/a m p) +
      D (D g) y (axis 1) (D F x w) j := by
    conv_lhs => rw [he.fderiv.fderiv_eq,d2 hF hg,q,hy,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,l₁]
  have z₃ := congrFun ((congrArg (fun L : E →L[ℝ] E →L[ℝ] E →L[ℝ] E => L k k k)
    (he.fderiv.fderiv.fderiv_eq (𝕜 := ℝ))).trans (d3 hF hg k)) j
  rw [r,q,hy,map_smul,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,l₁] at z₃
  obtain ⟨h₁,b₁,c₁⟩ := expanded h hf m.2 (other m.2) m.1 t
  obtain ⟨h₂,b₂,c₂⟩ := expanded h hf m.2 (other m.2) j t
  have z := z₂ k
  have w := z₂ e
  unfold F k at z w
  unfold e at w
  rw [hy,h₁,h₂] at z
  rw [hx,map_smul,Pi.smul_apply,smul_eq_mul,b₁,b₂] at w
  unfold k at z₃
  rw [h₁,c₁,c₂] at z₃
  have hm : (B m.2 (other m.2) j t p - c m p/a m p*B m.2 (other m.2) m.1 t p)/a m p =
      D (D g) y (axis 1) (axis 0) j := by
    rw [w,div_eq_iff ha]
    ring
  unfold tests
  dsimp only
  rw [hm]
  refine Prod.ext l₂.symm (Prod.ext ?_ (Prod.ext rfl ?_))
  · rw [z]; ring
  · rw [z₃]; ring

theorem reduceExists (m : Minor) (h : Represents p f x) (hf : Local f x) (ha : a m p ≠ 0) :
    ∃ g, Local g (flatten m f x) ∧ f =ᶠ[𝓝 x] g ∘ flatten m f := by
  let F := flatten m f
  have hs : Function.Surjective (D F x) := by
    obtain ⟨hx,hy⟩ := flatFrame m h hf ha
    intro v
    refine ⟨(v 0 / a m p) • axis m.2 + v 1 • dir m.2 (other m.2) (b m p/a m p),?_⟩
    unfold F
    rw [map_add,map_smul,map_smul,hx,hy,smul_smul,div_mul_cancel₀ _ ha]
    exact (axisSplit v 0).symm
  let A := (LinearEquiv.ofBijective (D F x).toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt F (A : E →L[ℝ] E) x := hasD (localFlat m hf)
  have hF : Local F x := localFlat m hf
  let e := hF.atPoint.toOpenPartialHomeomorph F hA (by simp)
  have hp : x ∈ e.source := hF.atPoint.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hq : F x ∈ e.target := e.map_source hp
  have he : e.symm (F x) = x := e.left_inv hp
  have hi : Tendsto e.symm (𝓝 (F x)) (𝓝 x) := by
    have ht := (e.continuousAt_symm hq).tendsto
    rwa [he] at ht
  have hD : ∀ᶠ u in 𝓝 x, ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = D F u := by
    refine (hF.atPoint.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (t := Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) ?_
    rw [hA.fderiv]
    exact A.nhds
  have hloc : Local e.symm (F x) := by
    have ev : ∀ᶠ y in 𝓝 (F x), ContDiffAt ℝ (⊤ : ℕ∞) e.symm y := by
      filter_upwards [e.open_target.eventually_mem hq,hi.eventually hF.eventually,hi.eventually hD]
        with y hy hu hb
      obtain ⟨B,hB⟩ := hb
      apply e.contDiffAt_symm (f₀' := B) hy _ hu.atPoint
      rw [hB]
      exact hasD hu
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ev
    exact ⟨U,ho,hx,fun u hu => (show ContDiffAt ℝ (⊤ : ℕ∞) e.symm u from hU hu).contDiffWithinAt⟩
  refine ⟨f ∘ e.symm,Local.compose (by rw [he]; exact hf) hloc,?_⟩
  filter_upwards [e.open_source.eventually_mem hp] with u hu
  exact congrArg f (e.left_inv hu).symm

end
end JointTopology.SurfaceJets
