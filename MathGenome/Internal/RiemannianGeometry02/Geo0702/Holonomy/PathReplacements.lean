import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PathReplacements
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.VanKampen
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Geo0702.Holonomy.PathReplacements

open Set unitInterval CategoryTheory TopologicalSpace
open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.CurveData P202.GeodesicData
  P202.CurveConnectionData P202.ConvexNormalData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PathReplacements

universe u v w w₁

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private abbrev ConvexNeighborhood (g : RiemannianMetric S) (p : M) (U : Set M) :=
  IsConvexNormalNeighborhood S g (leviCivitaConnectionValue g) p U

private theorem localConvex (g : RiemannianMetric S) (p : M) (O : Set M)
    (hO : IsOpen O) (hp : p ∈ O) :
    ∃ U : Set M, U ⊆ O ∧ ConvexNeighborhood g p U :=
  P202.Geometry.ConvexNormalNeighborhoods.convex_neighborhoods S g
    (leviCivitaConnectionValue g) (Geo0702.leviCivitaConnection_spec g) p O hO hp

private theorem minimizingAffine {g : RiemannianMetric S} {a b : M}
    {γ : PiecewiseC1Curve S 0 1}
    (hγ : IsMinimizingGeodesic S g (leviCivitaConnectionValue g) a b γ) :
    ∃ p : Path a b, (∀ t : I, p t = γ t) ∧ AffinePath g p := by
  let p : Path a b :=
    { toFun := fun t : I => γ t
      continuous_toFun := γ.continuousOn.domRestrict
      source' := hγ.1
      target' := hγ.2.1 }
  obtain ⟨V, hV, htrace⟩ := hγ.2.2.1
  obtain ⟨J, r, hJ, hr, heq⟩ := Geo0701.GeodesicSegments.extend_closed
    (leviCivitaConnectionValue g) V zero_lt_one
    (fun t ht => P202.Geometry.ParallelTransport.hasVelocityWithinAt_mono
      (hV t ht).1 (subset_univ _))
    (fun t ht => P202.Geometry.SecondVariation.hasCovariantDerivativeWithinAt_mono
      (leviCivitaConnectionValue g) (hV t ht).2 (subset_univ _))
  exact ⟨p, fun _ => rfl, restrictSegmentValue _ J r hr zero_lt_one hJ,
    fun t => (htrace t.property).trans (congrArg Sigma.fst (heq t.property)).symm⟩

/-- One minimizing affine segment serves all convex neighborhoods incident to
an edge, by ambient uniqueness of the minimizing segment. -/
private theorem chooseEdge {g : RiemannianMetric S} {a b : M} (p : Path a b)
    (boundary : Prop)
    (h : ¬ boundary → ∃ (c : M) (V : Set M), ConvexNeighborhood g c V ∧ range p ⊆ V) :
    ∃ q : Path a b, (boundary → q = p) ∧ (¬ boundary → AffinePath g q) ∧
      ∀ (c : M) (V : Set M), ConvexNeighborhood g c V → range p ⊆ V → range q ⊆ V := by
  classical
  by_cases hb : boundary
  · exact ⟨p, fun _ => rfl, fun hn => (hn hb).elim, fun _ _ _ hs => hs⟩
  obtain ⟨c, V, hV, hp⟩ := h hb
  have ha : a ∈ V := hp ⟨0, p.source⟩
  have hb' : b ∈ V := hp ⟨1, p.target⟩
  obtain ⟨_, _, _, seg, hs, _⟩ := hV
  obtain ⟨γ, _, hγ⟩ := (hs a ha b hb').1
  obtain ⟨q, hq, hqa⟩ := minimizingAffine hγ
  refine ⟨q, fun hc => (hb hc).elim, fun _ => hqa, ?_⟩
  rintro c W ⟨_, _, _, seg', hs', _⟩ hp' _ ⟨t, rfl⟩
  have ht := hs' a (hp' ⟨0, p.source⟩) b (hp' ⟨1, p.target⟩)
  rw [hq t, ht.2.2.1 γ hγ t.property]
  exact ht.2.1 t t.property

private noncomputable def node {k : ℕ} (hk : 0 < k) (i : Fin (k + 1)) : I :=
  ⟨(i.val : ℝ) / k, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hk)).2 (by exact_mod_cast (show i.val ≤ k by omega))⟩

private theorem node_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (node hk) := by
  intro i j hij
  change (i.val : ℝ) / k < (j.val : ℝ) / k
  have hi : i.val < j.val := hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hi) (by exact_mod_cast hk)

@[simp] private theorem node_first {k : ℕ} (hk : 0 < k) : node hk 0 = 0 := by
  apply Subtype.ext
  simp [node]

@[simp] private theorem node_last {k : ℕ} (hk : 0 < k) : node hk (Fin.last k) = 1 := by
  apply Subtype.ext
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  simp [node, hne]

private theorem row_mem {x y : M} {p q : Path x y} (H : p.Homotopy q)
    {s a b : I} {W : Set M} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, H (s, t) ∈ W) :
    range ((row H s).subpath a b) ⊆ W := by
  rw [Path.range_subpath_of_le _ _ _ hab]
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

private theorem column_mem {x y : M} {p q : Path x y} (H : p.Homotopy q)
    {s a b : I} {W : Set M} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, H (t, s) ∈ W) :
    range ((column H s).subpath a b) ⊆ W := by
  rw [Path.range_subpath_of_le _ _ _ hab]
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

private theorem convexHomotopy {g : RiemannianMetric S} {c a b : M} {W : Set M}
    (hW : ConvexNeighborhood g c W) (p q : Path a b)
    (hp : range p ⊆ W) (hq : range q ⊆ W) :
    ∃ H : p.Homotopy q, range H ⊆ W := by
  obtain ⟨_, _, _, seg, hs, _⟩ := hW
  let f : I × I → M := fun z => seg (p z.2) (q z.2) z.1
  have hseg (t : I) := hs (p t) (hp ⟨t, rfl⟩) (q t) (hq ⟨t, rfl⟩)
  have hf : Continuous f := by
    let j : I × I → ℝ × (M × M) := fun z => (z.1, p z.2, q z.2)
    have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk
      ((p.continuous.comp continuous_snd).prodMk (q.continuous.comp continuous_snd))
    rw [continuous_iff_continuousAt]
    intro z
    have hz : ContinuousAt (fun u : ℝ × (M × M) => seg u.2.1 u.2.2 u.1) (j z) :=
      ((hseg z.2).2.2.2.2 z.1 z.1.property).1
    exact hz.comp (hj.continuousAt (x := z))
  have h₀ (t : I) : f (0, t) = p t := by
    obtain ⟨γ, htrace, hγ⟩ := (hseg t).1
    exact (htrace (0 : I).property).symm.trans hγ.1
  have h₁ (t : I) : f (1, t) = q t := by
    obtain ⟨γ, htrace, hγ⟩ := (hseg t).1
    exact (htrace (1 : I).property).symm.trans hγ.2.1
  have hfix (s t : I) (h : p t = q t) : f (s, t) = p t :=
    (hseg t).2.2.2.1 h s s.property
  let H : p.Homotopy q :=
    { toFun := f
      continuous_toFun := hf
      map_zero_left := h₀
      map_one_left := h₁
      prop' := fun s t ht => hfix s t (by rcases ht with rfl | rfl <;> simp) }
  exact ⟨H, fun _ ⟨z, hz⟩ => hz ▸ (hseg z.2).2.1 z.1 z.1.property⟩

theorem replacementGrid_exists : ReplacementGridExists.{u,v} := by
  classical
  intro n M _ S g ι U hU hcover x y p q H
  let cover : Set (Opens M) :=
    {W | ∃ c : M, ConvexNeighborhood g c W ∧ ∃ i, (W : Set M) ⊆ U i}
  have hc (z : M) : ∃ W : Opens M, W ∈ cover ∧ z ∈ W := by
    obtain ⟨i, hi⟩ := hcover z
    obtain ⟨W, hsub, hW⟩ := localConvex g z (U i) (hU i) hi
    exact ⟨⟨W, hW.1⟩, ⟨z, hW, i, hsub⟩, hW.2.1⟩
  obtain ⟨k, hk, h⟩ := P202.Topology.VanKampenProof.homotopy_has_subdivision cover hc H
  choose W hW hrect using h
  have hv (i j : Fin k) : ∃ c : M, ConvexNeighborhood g c (W i j) ∧
      ∃ l, (W i j : Set M) ⊆ U l := hW i j
  choose c hcW coverIndex hsub using hv
  let t := node hk
  have hmono : StrictMono t := node_strictMono hk
  have hle (i : Fin k) : t i.castSucc ≤ t i.succ := hmono.monotone (show i.val ≤ i.val + 1 by omega)
  have hr (i j : Fin k) (z : I × I)
      (hz₁ : z.1 ∈ Icc (t i.castSucc) (t i.succ))
      (hz₂ : z.2 ∈ Icc (t j.castSucc) (t j.succ)) : H z ∈ W i j := by
    apply hrect i j z
    · exact hz₁.1
    · have h := hz₁.2
      change (z.1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / k at h
      simpa only [Nat.cast_succ] using h
    · exact hz₂.1
    · have h := hz₂.2
      change (z.2 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / k at h
      simpa only [Nat.cast_succ] using h
  let horizontal (i : Fin (k + 1)) (j : Fin k) :=
    (row H (t i)).subpath (t j.castSucc) (t j.succ)
  let vertical (i : Fin k) (j : Fin (k + 1)) :=
    (column H (t j)).subpath (t i.castSucc) (t i.succ)
  have hhl (i j : Fin k) : range (horizontal i.castSucc j) ⊆ W i j :=
    row_mem H (hle j) (fun z hz => hr i j (_, z) (left_mem_Icc.mpr (hle i)) hz)
  have hhu (i j : Fin k) : range (horizontal i.succ j) ⊆ W i j :=
    row_mem H (hle j) (fun z hz => hr i j (_, z) (right_mem_Icc.mpr (hle i)) hz)
  have hvl (i j : Fin k) : range (vertical i j.castSucc) ⊆ W i j :=
    column_mem H (hle i) (fun z hz => hr i j (z, _) hz (left_mem_Icc.mpr (hle j)))
  have hvr (i j : Fin k) : range (vertical i j.succ) ⊆ W i j :=
    column_mem H (hle i) (fun z hz => hr i j (z, _) hz (right_mem_Icc.mpr (hle j)))
  have hindex (i : Fin (k + 1)) (hi : i ≠ Fin.last k) : i.val < k := by
    have hne : i.val ≠ k := fun h => hi (Fin.ext h)
    omega
  have hh (i : Fin (k + 1)) (j : Fin k)
      (hi : ¬ (i = 0 ∨ i = Fin.last k)) :
      ∃ (z : M) (V : Set M), ConvexNeighborhood g z V ∧ range (horizontal i j) ⊆ V := by
    let l := i.castLT (hindex i (fun h => hi (Or.inr h)))
    exact ⟨c l j, W l j, hcW l j, hhl l j⟩
  have hve (i : Fin k) (j : Fin (k + 1))
      (hj : ¬ (j = 0 ∨ j = Fin.last k)) :
      ∃ (z : M) (V : Set M), ConvexNeighborhood g z V ∧ range (vertical i j) ⊆ V := by
    let l := j.castLT (hindex j (fun h => hj (Or.inr h)))
    exact ⟨c i l, W i l, hcW i l, hvl i l⟩
  choose Hh Hhb Hhi Hhr using
    fun i j => chooseEdge (horizontal i j) (i = 0 ∨ i = Fin.last k) (hh i j)
  choose Hv Hvb Hvi Hvr using
    fun i j => chooseEdge (vertical i j) (j = 0 ∨ j = Fin.last k) (hve i j)
  refine ⟨k, hk, ⟨{
    t := t
    strictMono := hmono
    first := node_first hk
    last := node_last hk
    cell := coverIndex
    cell_image := fun i j z hz ht => hsub i j (hr i j z hz ht)
    horizontal := Hh
    vertical := Hv
    horizontal_boundary := Hhb
    vertical_boundary := Hvb
    horizontal_interior := fun i j h₀ h₁ => Hhi i j (fun h => h.elim h₀ h₁)
    vertical_interior := fun i j h₀ h₁ => Hvi i j (fun h => h.elim h₀ h₁)
    horizontal_lower := fun i j => (Hhr i.castSucc j _ _ (hcW i j) (hhl i j)).trans (hsub i j)
    horizontal_upper := fun i j => (Hhr i.succ j _ _ (hcW i j) (hhu i j)).trans (hsub i j)
    vertical_left := fun i j => (Hvr i j.castSucc _ _ (hcW i j) (hvl i j)).trans (hsub i j)
    vertical_right := fun i j => (Hvr i j.succ _ _ (hcW i j) (hvr i j)).trans (hsub i j)
    cell_homotopy := by
      intro i j
      have h₁ : range ((Hh i.castSucc j).trans (Hv i j.succ)) ⊆ W i j := by
        exact (Path.trans_range (Hh i.castSucc j) (Hv i j.succ)).le.trans
          (union_subset (Hhr i.castSucc j _ _ (hcW i j) (hhl i j))
            (Hvr i j.succ _ _ (hcW i j) (hvr i j)))
      have h₂ : range ((Hv i j.castSucc).trans (Hh i.succ j)) ⊆ W i j := by
        exact (Path.trans_range (Hv i j.castSucc) (Hh i.succ j)).le.trans
          (union_subset (Hvr i j.castSucc _ _ (hcW i j) (hvl i j))
            (Hhr i.succ j _ _ (hcW i j) (hhu i j)))
      obtain ⟨K, hK⟩ := convexHomotopy (hcW i j) _ _ h₁ h₂
      exact ⟨K, hK.trans (hsub i j)⟩
  }⟩⟩

private theorem intervalCover {k : ℕ} {t : Fin (k + 1) → I}
    (ht₀ : t 0 = 0) (ht₁ : t (Fin.last k) = 1) (hk : 0 < k) (s : I) :
    ∃ i : Fin k, s ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  have hex : ∃ i : Fin k, s ≤ t i.succ := by
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    have he : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
    rw [he, ht₁]
    exact s.property.2
  let i := Fin.find (fun j => s ≤ t j.succ) hex
  refine ⟨i, ?_, Fin.find_spec hex⟩
  by_cases hi : i.val = 0
  · rw [show i.castSucc = 0 from Fin.ext hi, ht₀]
    exact s.property.1
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hji : j < i := show i.val - 1 < i.val by omega
    have hn := Fin.find_min hex hji
    have he : j.succ = i.castSucc := Fin.ext (show i.val - 1 + 1 = i.val by omega)
    rw [he] at hn
    exact le_of_not_ge hn

private noncomputable def parameter (a b s : I) : I :=
  projIcc 0 1 zero_le_one (((s : ℝ) - a) / ((b : ℝ) - a))

private theorem parameter_continuous (a b : I) : Continuous (parameter a b) :=
  continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)

private theorem parameter_convexComb {a b : I} (hab : a < b) (s : I) :
    parameter a b (Icc.convexComb a b s) = s := by
  have hpos : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have heq : (((Icc.convexComb a b s : I) : ℝ) - a) / ((b : ℝ) - a) = s := by
    rw [div_eq_iff hpos.ne', Icc.coe_convexComb]
    ring
  unfold parameter
  rw [heq, projIcc_of_mem zero_le_one s.property]

private theorem convexComb_parameter {a b s : I} (hab : a < b) (hs : s ∈ Icc a b) :
    Icc.convexComb a b (parameter a b s) = s := by
  have h := (Path.range_subpathAux a b).symm
  obtain ⟨v, rfl⟩ : s ∈ range (Icc.convexComb a b) := by rwa [← h, uIcc_of_le hab.le]
  rw [parameter_convexComb hab]

private theorem parameter_left {a b : I} (hab : a < b) : parameter a b a = 0 := by
  simpa using parameter_convexComb hab (0 : I)

private theorem parameter_right {a b : I} (hab : a < b) : parameter a b b = 1 := by
  simpa using parameter_convexComb hab (1 : I)

private theorem pasteHomotopies {a b : M} (p : Path a b) {k : ℕ} (hk : 0 < k)
    (t : Fin (k + 1) → I) (ht : StrictMono t) (h₀ : t 0 = 0) (h₁ : t (Fin.last k) = 1)
    (e : ∀ i : Fin k, Path (p (t i.castSucc)) (p (t i.succ)))
    (L : ∀ i, (p.subpath (t i.castSucc) (t i.succ)).Homotopy (e i))
    (O : Set M) (hL : ∀ i, range (L i) ⊆ O) :
    ∃ (q : Path a b) (H : p.Homotopy q), range H ⊆ O ∧ range q ⊆ O ∧
      ∀ i s, q (Icc.convexComb (t i.castSucc) (t i.succ) s) = e i s := by
  classical
  let J (i : Fin k) := Icc (t i.castSucc) (t i.succ)
  have hlt (i : Fin k) : t i.castSucc < t i.succ :=
    ht (show i.val < i.val + 1 by omega)
  let f (i : Fin k) (z : I × I) := L i (z.1, parameter (t i.castSucc) (t i.succ) z.2)
  have hf (i : Fin k) : Continuous (f i) :=
    (L i).continuous.comp (continuous_fst.prodMk ((parameter_continuous _ _).comp continuous_snd))
  have hagree (i j : Fin k) (z : I × I) (hi : z.2 ∈ J i) (hj : z.2 ∈ J j) :
      f i z = f j z := by
    have hordered (i j : Fin k) (hi : z.2 ∈ J i) (hj : z.2 ∈ J j) (hij : i < j) :
        f i z = f j z := by
      have hle : i.succ ≤ j.castSucc := show i.val + 1 ≤ j.val by omega
      have hright : z.2 = t i.succ := le_antisymm hi.2 ((ht.monotone hle).trans hj.1)
      have hleft : z.2 = t j.castSucc := le_antisymm (hi.2.trans (ht.monotone hle)) hj.1
      calc
        f i z = p (t i.succ) := by simp [f, hright, parameter_right (hlt i)]
        _ = p (t j.castSucc) := congrArg p (hright.symm.trans hleft)
        _ = f j z := by simp [f, hleft, parameter_left (hlt j)]
    rcases lt_trichotomy i j with h | rfl | h
    · exact hordered i j hi hj h
    · rfl
    · exact (hordered j i hj hi h).symm
  let idx (s : I) := Classical.choose (intervalCover h₀ h₁ hk s)
  have hidx (s : I) : s ∈ J (idx s) := Classical.choose_spec (intervalCover h₀ h₁ hk s)
  let G (z : I × I) := f (idx z.2) z
  have hG (i : Fin k) (z : I × I) (hz : z.2 ∈ J i) : G z = f i z :=
    hagree _ _ _ (hidx _) hz
  let K (i : Fin k) : Set (I × I) := Prod.snd ⁻¹' J i
  have hcov : ⋃ i, K i = univ := by
    ext z
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨idx z.2, hidx z.2⟩⟩
  have hcont : Continuous G :=
    (locallyFinite_of_finite K).continuous hcov
      (fun i => isClosed_Icc.preimage continuous_snd)
      (fun i => (hf i).continuousOn.congr (fun z hz => hG i z hz))
  have hstart (s : I) : G (0, s) = p s := by
    change L (idx s) (0, _) = p s
    rw [(L (idx s)).apply_zero]
    change p (Icc.convexComb _ _ (parameter _ _ s)) = p s
    rw [convexComb_parameter (hlt (idx s)) (hidx s)]
  have hleft (r : I) : G (r, 0) = a := by
    let i : Fin k := ⟨0, hk⟩
    have he : t i.castSucc = 0 := h₀
    have hm : (0 : I) ∈ J i := by
      change (0 : I) ∈ Icc (t i.castSucc) (t i.succ)
      rw [← he]
      exact left_mem_Icc.mpr (hlt i).le
    rw [hG i _ hm]
    change L i (r, parameter _ _ 0) = a
    have hv := (congrArg (parameter (t i.castSucc) (t i.succ)) he).symm.trans
      (parameter_left (hlt i))
    rw [hv, Path.Homotopy.source]
    exact (congrArg p he).trans p.source
  have hright (r : I) : G (r, 1) = b := by
    let i : Fin k := ⟨k - 1, by omega⟩
    have he' : i.succ = Fin.last k := Fin.ext (show k - 1 + 1 = k by omega)
    have he : t i.succ = 1 := (congrArg t he').trans h₁
    have hm : (1 : I) ∈ J i := by
      change (1 : I) ∈ Icc (t i.castSucc) (t i.succ)
      rw [← he]
      exact right_mem_Icc.mpr (hlt i).le
    rw [hG i _ hm]
    change L i (r, parameter _ _ 1) = b
    have hv := (congrArg (parameter (t i.castSucc) (t i.succ)) he).symm.trans
      (parameter_right (hlt i))
    rw [hv, Path.Homotopy.target]
    exact (congrArg p he).trans p.target
  let q : Path a b :=
    { toFun := fun s => G (1, s)
      continuous_toFun := hcont.comp (continuous_const.prodMk continuous_id)
      source' := hleft 1
      target' := hright 1 }
  let H : p.Homotopy q :=
    { toFun := G
      continuous_toFun := hcont
      map_zero_left := hstart
      map_one_left := fun _ => rfl
      prop' := by
        intro r s hs
        rcases hs with rfl | rfl
        · exact (hleft r).trans p.source.symm
        · exact (hright r).trans p.target.symm }
  have hgO (z : I × I) : G z ∈ O := hL (idx z.2) ⟨_, rfl⟩
  refine ⟨q, H, range_subset_iff.mpr hgO, range_subset_iff.mpr (fun z => hgO (1, z)), ?_⟩
  intro i s
  have hz : Icc.convexComb (t i.castSucc) (t i.succ) s ∈ J i :=
    ⟨Icc.le_convexComb (hlt i).le s, Icc.convexComb_le (hlt i).le s⟩
  change G _ = _
  rw [hG i _ hz]
  change L i (1, parameter _ _ (Icc.convexComb _ _ s)) = _
  rw [parameter_convexComb (hlt i)]
  exact (L i).apply_one s

theorem brokenRepresentative : BrokenRepresentative.{u} := by
  classical
  intro n M _ S g a b p O hO hp
  let cover : Set (Opens I) := {A | ∃ (c : M) (W : Set M),
    W ⊆ O ∧ ConvexNeighborhood g c W ∧ (A : Set I) = p ⁻¹' W}
  have hc (s : I) : ∃ A ∈ cover, s ∈ A := by
    obtain ⟨W, hsub, hW⟩ := localConvex g (p s) O hO (hp ⟨s, rfl⟩)
    exact ⟨⟨p ⁻¹' W, hW.1.preimage p.continuous⟩, ⟨p s, W, hsub, hW, rfl⟩, hW.2.1⟩
  let idPath : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  obtain ⟨k, hk, h⟩ := P202.Topology.VanKampenProof.homotopy_has_subdivision
    cover hc (Path.Homotopy.refl idPath)
  let t := node hk
  let firstCell : Fin k := ⟨0, hk⟩
  have hl (i : Fin k) : ∃ q : Path (p (t i.castSucc)) (p (t i.succ)),
      AffinePath g q ∧ ∃ H : (p.subpath (t i.castSucc) (t i.succ)).Homotopy q,
        range H ⊆ O := by
    obtain ⟨A, ⟨c, W, hsub, hW, heq⟩, hA⟩ := h firstCell i
    have hle : t i.castSucc ≤ t i.succ :=
      (node_strictMono hk).monotone (show i.val ≤ i.val + 1 by omega)
    let pi := p.subpath (t i.castSucc) (t i.succ)
    have hpi : range pi ⊆ W := by
      change range (p.subpath _ _) ⊆ W
      rw [Path.range_subpath_of_le _ _ _ hle]
      rintro _ ⟨s, hs, rfl⟩
      have hs₁ := hs.2
      change (s : ℝ) ≤ (((i.val + 1 : ℕ) : ℝ) / k) at hs₁
      have hz := hA ((0 : I), s) (by simp [firstCell]) (by positivity) hs.1
        (by simpa only [Nat.cast_succ] using hs₁)
      exact (show s ∈ p ⁻¹' W by rw [← heq]; exact hz)
    obtain ⟨q, _, hqa, hq⟩ := chooseEdge pi False (fun _ => ⟨c, W, hW, hpi⟩)
    obtain ⟨H, hH⟩ := convexHomotopy hW pi q hpi (hq c W hW hpi)
    exact ⟨q, hqa (fun h => h), H, hH.trans hsub⟩
  choose e he L hL using hl
  obtain ⟨q, H, hH, hq, harcs⟩ :=
    pasteHomotopies p hk t (node_strictMono hk) (node_first hk) (node_last hk) e L O hL
  refine ⟨q, hq, ⟨k, t, node_strictMono hk, node_first hk, node_last hk, ?_⟩, H, hH⟩
  intro i
  obtain ⟨s, hs⟩ := he i
  exact ⟨s, fun z => (harcs i z).trans (hs z)⟩

/-- Reparametrize a compact segment by an affine map that carries the new
parameter interval into the old one. The open geodesic domain is pulled back
along the same affine map. -/
private theorem reparamSegment {C : Connection (tangentBundle S)} {a b c d : ℝ}
    (s : Segment C a b) (hcd : c < d) (m k : ℝ)
    (hmap : MapsTo (fun t : ℝ => m * t + k) (Icc c d) (Icc a b)) :
    ∃ r : Segment C c d, ∀ t : Icc c d, (r.phase t).1 =
      (s.phase ⟨m * t.val + k, hmap t.property⟩).1 := by
  obtain ⟨J, q, hJ, hq, heq⟩ := s.extends_geodesic
  let K : D13Unified.OpenTimeInterval :=
    { carrier := affineDomain J.carrier m k
      nonempty := ⟨c, hJ (hmap (left_mem_Icc.mpr hcd.le))⟩
      ordConnected := by
        rcases le_total 0 m with hm | hm
        · exact J.ordConnected.preimage_mono (fun x y h =>
            add_le_add_left (mul_le_mul_of_nonneg_left h hm) k)
        · exact J.ordConnected.preimage_anti (fun x y h =>
            add_le_add_left (mul_le_mul_of_nonpos_left h hm) k)
      isOpen := show IsOpen ((fun t : ℝ => m * t + k) ⁻¹' J.carrier) from
        J.isOpen.preimage (by fun_prop) }
  let r := restrictSegmentValue C K (affineCurve S q m k)
    (Geo0702.isAffineGeodesicOn_reparam S C J.carrier q m k hq)
    hcd (fun _ ht => hJ (hmap ht))
  refine ⟨r, fun t => ?_⟩
  change (q (m * t.val + k)).1 = _
  exact congrArg Sigma.fst (heq ⟨_, hmap t.property⟩)

/-- The unit-subpath formulation gives a broken geodesic in the shared
compact-segment representation, with the original path as its exact trace. -/
theorem brokenPath_has_trace {g : RiemannianMetric S} {a b : M} {p : Path a b}
    (hp : BrokenPath g p) :
    ∃ B : Broken (leviCivitaConnectionValue g),
      B.node 0 = 0 ∧ B.node (Fin.last B.pieces) = 1 ∧
      ∀ (i : Fin B.pieces) (s : Icc (B.node i.castSucc) (B.node i.succ))
        (hs : s.val ∈ I), ((B.segment i).phase s).1 = p ⟨s.val, hs⟩ := by
  classical
  obtain ⟨k, t, ht, h₀, h₁, hp⟩ := hp
  have hh (i : Fin k) : (t i.castSucc : ℝ) < (t i.succ : ℝ) :=
    ht (show i.val < i.val + 1 from Nat.lt_succ_self _)
  have hs (i : Fin k) :
      ∃ r : Segment (leviCivitaConnectionValue g) (t i.castSucc : ℝ) (t i.succ : ℝ),
        ∀ (s : Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) (hs : s.val ∈ I),
          (r.phase s).1 = p ⟨s.val, hs⟩ := by
    obtain ⟨r, hr⟩ := hp i
    let x := (t i.castSucc : ℝ)
    let y := (t i.succ : ℝ)
    have hxy : x < y := hh i
    have hn : 0 < y - x := sub_pos.mpr hxy
    have hmap : MapsTo (fun z : ℝ => (y - x)⁻¹ * z + (-(y - x)⁻¹ * x))
        (Icc x y) (Icc 0 1) := by
      intro z hz
      have he : (y - x)⁻¹ * z + (-(y - x)⁻¹ * x) = (z - x) / (y - x) := by
        rw [div_eq_inv_mul]
        ring
      change (y - x)⁻¹ * z + -(y - x)⁻¹ * x ∈ Icc 0 1
      rw [he]
      exact ⟨div_nonneg (sub_nonneg.mpr hz.1) hn.le, (div_le_one hn).mpr (by linarith [hz.2])⟩
    obtain ⟨l, hl⟩ := reparamSegment r hxy (y - x)⁻¹ (-(y - x)⁻¹ * x) hmap
    refine ⟨l, fun s hI => ?_⟩
    rw [hl]
    let z : I := ⟨s.val, hI⟩
    have hparam : (⟨(y - x)⁻¹ * s.val + -(y - x)⁻¹ * x, hmap s.property⟩ : I) =
        parameter (t i.castSucc) (t i.succ) z := by
      unfold parameter
      have he : (y - x)⁻¹ * s.val + -(y - x)⁻¹ * x = (s.val - x) / (y - x) := by
        rw [div_eq_inv_mul]
        ring
      change _ = projIcc 0 1 zero_le_one ((s.val - x) / (y - x))
      rw [← he, projIcc_of_mem _ (hmap s.property)]
    exact (hr _).symm.trans (congrArg (fun w => p (Icc.convexComb _ _ w)) hparam |>.trans
      (congrArg p (convexComb_parameter (hh i) s.property)))
  choose r hr using hs
  let B : Broken (leviCivitaConnectionValue g) :=
    { pieces := k
      node := fun i => t i
      increasing := fun i j h => ht h
      point := fun i => p (t i)
      segment := r
      starts := fun i => hr i (r i).left (t i.castSucc).property
      finishes := fun i => hr i (r i).right (t i.succ).property }
  exact ⟨B, congrArg Subtype.val h₀, congrArg Subtype.val h₁, hr⟩

/-- A literal trace of a shared broken geodesic has the corresponding unit
subpath presentation. -/
theorem brokenPath_of_trace {g : RiemannianMetric S} {a b : M} {p : Path a b}
    (B : Broken (leviCivitaConnectionValue g)) (h₀ : B.node 0 = 0)
    (h₁ : B.node (Fin.last B.pieces) = 1)
    (htrace : ∀ (i : Fin B.pieces) (s : Icc (B.node i.castSucc) (B.node i.succ))
      (hs : s.val ∈ I), ((B.segment i).phase s).1 = p ⟨s.val, hs⟩) : BrokenPath g p := by
  have hm (i : Fin (B.pieces + 1)) : B.node i ∈ I :=
    ⟨h₀ ▸ B.increasing.monotone (Fin.zero_le i),
      h₁ ▸ B.increasing.monotone (Fin.le_last i)⟩
  let t (i : Fin (B.pieces + 1)) : I := ⟨B.node i, hm i⟩
  refine ⟨B.pieces, t, fun _ _ h => B.increasing h, Subtype.ext h₀, Subtype.ext h₁, ?_⟩
  intro i
  let x := B.node i.castSucc
  let y := B.node i.succ
  have hxy : x ≤ y := (B.segment i).ordered.le
  have he (z : I) : (y - x) * z.val + x = (Icc.convexComb (t i.castSucc) (t i.succ) z).val := by
    rw [Icc.coe_convexComb]
    change (y - x) * z.val + x = (1 - z.val) * x + z.val * y
    ring
  have hmap : MapsTo (fun z : ℝ => (y - x) * z + x) (Icc 0 1) (Icc x y) := by
    intro z hz
    change (y - x) * z + x ∈ Icc x y
    rw [he ⟨z, hz⟩]
    have hh : t i.castSucc ≤ t i.succ := hxy
    exact ⟨Icc.le_convexComb hh _, Icc.convexComb_le hh _⟩
  obtain ⟨r, hr⟩ := reparamSegment (B.segment i) zero_lt_one (y - x) x hmap
  refine ⟨r, fun z => ?_⟩
  rw [hr]
  let w := Icc.convexComb (t i.castSucc) (t i.succ) z
  have hz : (y - x) * z.val + x ∈ I := (he z).symm ▸ w.property
  change p w = _
  exact (congrArg p (Subtype.ext (he z).symm)).trans
    (htrace i ⟨_, hmap z.property⟩ hz).symm

section Assignment

open P202.Topology.VanKampenProof (comp_list comp_list_chain_commute)

variable {g : RiemannianMetric S} {ι : Type v} {U : ι → Set M}
  {A : Type w} [Groupoid.{w₁} A] {F : M → A} (T : PathAssignment g U F)

private theorem admissible_cast {a b a' b' : M} (p : Path a b)
    (ha : a' = a) (hb : b' = b) (hp : T.admissible p) :
    T.admissible (p.cast ha hb) := by
  cases ha
  cases hb
  exact hp

private theorem value_cast {a b a' b' : M} (p : Path a b)
    (ha : a' = a) (hb : b' = b) (hp : T.admissible p) (hp' : T.admissible (p.cast ha hb)) :
    T.value (p.cast ha hb) hp' =
      eqToHom (congrArg F ha) ≫ T.value p hp ≫ eqToHom (congrArg F hb.symm) := by
  cases ha
  cases hb
  simp

private theorem value_congr {a b : M} {p q : Path a b} (h : p = q)
    (hp : T.admissible p) (hq : T.admissible q) : T.value p hp = T.value q hq := by
  cases h
  rfl

private theorem constant_cast {a b c : M} (p : Path a b) (ha : a = c) (hb : b = c)
    (h : ∀ s : I, p s = c) : p = (Path.refl c).cast ha hb := by
  ext s
  exact h s

private theorem value_constant_path {a b c : M} (p : Path a b) (ha : a = c) (hb : b = c)
    (h : ∀ s : I, p s = c) (hp : T.admissible p) :
    T.value p hp = eqToHom (congrArg F (ha.trans hb.symm)) := by
  cases ha
  cases hb
  have he : p = Path.refl a := by ext s; exact h s
  subst p
  simpa using T.value_constant a

private theorem value_subpath_trans {a b : M} (p : Path a b) (hp : T.admissible p)
    {s t u : I} (hst : s ≤ t) (htu : t ≤ u) :
    T.value (p.subpath s t) (T.subpath p hp s t) ≫
      T.value (p.subpath t u) (T.subpath p hp t u) =
    T.value (p.subpath s u) (T.subpath p hp s u) := by
  by_cases hsu : s = u
  · subst u
    have hst' := le_antisymm hst htu
    subst t
    simp [T.value_constant]
  have hlt : s < u := lt_of_le_of_ne (hst.trans htu) hsu
  let θ := parameter s u t
  let fr (z : I) : ℝ :=
    (θ : ℝ) * min (2 * (z : ℝ)) 1 + (1 - (θ : ℝ)) * max (2 * (z : ℝ) - 1) 0
  have hm : Monotone fr := by
    intro z z' h
    have hh : (z : ℝ) ≤ z' := h
    dsimp [fr]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (min_le_min_right _ (by linarith [hh])) θ.property.1)
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith [hh])) (by linarith [θ.property.2]))
  have h₀ : fr 0 = 0 := by norm_num [fr]
  have h₁ : fr 1 = 1 := by norm_num [fr]
  let f (z : I) : I :=
    ⟨fr z, h₀ ▸ hm (show (0 : I) ≤ z from z.property.1),
      h₁ ▸ hm (show z ≤ (1 : I) from z.property.2)⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    dsimp [fr]
    fun_prop
  have hf₀ : f 0 = 0 := Subtype.ext h₀
  have hf₁ : f 1 = 1 := Subtype.ext h₁
  have ht : (t : ℝ) = (1 - (θ : ℝ)) * s + (θ : ℝ) * u :=
    (congrArg Subtype.val (convexComb_parameter hlt ⟨hst, htu⟩)).symm
  have he : (p.subpath s t).trans (p.subpath t u) =
      (p.subpath s u).reparam f hc hf₀ hf₁ := by
    ext z
    rw [Path.trans_apply]
    split_ifs with hz
    · change p (Icc.convexComb s t _) = p (Icc.convexComb s u (f z))
      apply congrArg p
      apply Subtype.ext
      simp only [Icc.coe_convexComb]
      have hmin : min (2 * (z : ℝ)) 1 = 2 * z := min_eq_left (by linarith)
      have hmax : max (2 * (z : ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
      simp only [f, fr, hmin, hmax, mul_zero, add_zero]
      rw [ht]
      ring
    · change p (Icc.convexComb t u _) = p (Icc.convexComb s u (f z))
      apply congrArg p
      apply Subtype.ext
      simp only [Icc.coe_convexComb]
      have hmin : min (2 * (z : ℝ)) 1 = 1 := min_eq_right (by linarith [not_le.mp hz])
      have hmax : max (2 * (z : ℝ) - 1) 0 = 2 * z - 1 :=
        max_eq_left (by linarith [not_le.mp hz])
      simp only [f, fr, hmin, hmax, mul_one]
      rw [ht]
      ring
  let hr := he ▸ T.concat _ _ (T.subpath p hp s t) (T.subpath p hp t u)
  calc
    _ = T.value ((p.subpath s t).trans (p.subpath t u))
          (T.concat _ _ (T.subpath p hp s t) (T.subpath p hp t u)) :=
        (T.value_concat _ _ _ _).symm
    _ = T.value ((p.subpath s u).reparam f hc hf₀ hf₁) hr := value_congr T he _ _
    _ = _ := T.value_reparam _ _ f hc hm hf₀ hf₁ hr

private theorem value_subdivision {a b : M} (p : Path a b) (hp : T.admissible p)
    {k : ℕ} (t : Fin (k + 1) → I) (ht : Monotone t) :
    comp_list k (fun j => F (p (t j))) (fun j =>
      T.value (p.subpath (t j.castSucc) (t j.succ)) (T.subpath p hp _ _)) =
    T.value (p.subpath (t 0) (t (Fin.last k))) (T.subpath p hp _ _) := by
  induction k with
  | zero =>
    have he : p.subpath (t 0) (t (Fin.last 0)) = Path.refl (p (t 0)) :=
      Path.subpath_self p _
    exact (T.value_constant _).symm.trans (value_congr T he.symm _ _)
  | succ k ih =>
    have h₁ := ih (t ∘ Fin.castSucc) (ht.comp (fun _ _ h => h))
    have h₂ := value_subpath_trans T p hp
      (ht (Fin.zero_le (Fin.last k).castSucc))
      (ht (show (Fin.last k).castSucc ≤ (Fin.last (k + 1)) from by
        change k ≤ k + 1
        omega))
    exact (congrArg (fun f => f ≫ T.value (p.subpath (t (Fin.last k).castSucc)
      (t (Fin.last (k + 1)))) (T.subpath p hp _ _)) h₁).trans h₂

private theorem admissible_concat {k : ℕ} (x : Fin (k + 1) → M)
    (e : ∀ i : Fin k, Path (x i.castSucc) (x i.succ))
    (he : ∀ i, T.admissible (e i)) : T.admissible (Path.concat x e) := by
  induction k with
  | zero =>
    rw [Path.concat_zero]
    exact T.constant _
  | succ k ih =>
    rw [Path.concat_succ]
    exact T.concat _ _ (ih _ _ (fun j => he j.castSucc)) (he (Fin.last k))

private theorem admissible_rep {a b : M} (p : Path a b) :
    ∃ q : Path a b, T.admissible q ∧ p.Homotopic q := by
  obtain ⟨r, _, ⟨k, t, _, ht₀, ht₁, he⟩, H, _⟩ :=
    brokenRepresentative g p univ isOpen_univ (subset_univ _)
  let e (i : Fin k) := r.subpath (t i.castSucc) (t i.succ)
  let l := Path.concat (r ∘ t) e
  have hl : T.admissible l := admissible_concat T _ _ (fun i => T.affine _ (he i))
  have ha : a = r (t 0) := by rw [ht₀, r.source]
  have hb : b = r (t (Fin.last k)) := by rw [ht₁, r.target]
  let q := l.cast ha hb
  have hq : T.admissible q := admissible_cast T l ha hb hl
  have hh : q.Homotopic r := by
    let L := Path.Homotopy.concatSubpath r t
    have htrace : (r.subpath (t 0) (t (Fin.last k))).cast ha hb = r := by
      ext s
      change r (Icc.convexComb (t 0) (t (Fin.last k)) s) = r s
      rw [ht₀, ht₁, Icc.convexComb_zero_one]
    exact ⟨(L.pathCast ha hb).cast rfl htrace⟩
  exact ⟨q, hq, (show p.Homotopic r from ⟨H⟩).trans hh.symm⟩

private theorem value_homotopic {a b : M} {p q : Path a b}
    (hp : T.admissible p) (hq : T.admissible q)
    (H : p.Homotopy q) {k : ℕ} (G : ReplacementGrid g U H k) :
    T.value p hp = T.value q hq := by
  classical
  let z (i j : Fin (k + 1)) := H (G.t i, G.t j)
  have left (i : Fin (k + 1)) : z i 0 = a :=
    (congrArg (fun t : I => H (G.t i, t)) G.first).trans (H.source _)
  have right (i : Fin (k + 1)) : z i (Fin.last k) = b :=
    (congrArg (fun t : I => H (G.t i, t)) G.last).trans (H.target _)
  have row₀ : row H (G.t 0) = p.cast (H.source _) (H.target _) := by
    ext s
    exact (congrArg (fun t : I => H (t, s)) G.first).trans (H.apply_zero s)
  have row₁ : row H (G.t (Fin.last k)) = q.cast (H.source _) (H.target _) := by
    ext s
    exact (congrArg (fun t : I => H (t, s)) G.last).trans (H.apply_one s)
  have hrow₀ : T.admissible (row H (G.t 0)) := by
    rw [row₀]
    exact admissible_cast T _ _ _ hp
  have hrow₁ : T.admissible (row H (G.t (Fin.last k))) := by
    rw [row₁]
    exact admissible_cast T _ _ _ hq
  have hh (i : Fin (k + 1)) (j : Fin k) : T.admissible (G.horizontal i j) := by
    by_cases h₀ : i = 0
    · subst i
      rw [G.horizontal_boundary _ _ (Or.inl rfl)]
      exact T.subpath _ hrow₀ _ _
    by_cases h₁ : i = Fin.last k
    · subst i
      rw [G.horizontal_boundary _ _ (Or.inr rfl)]
      exact T.subpath _ hrow₁ _ _
    exact T.affine _ (G.horizontal_interior i j h₀ h₁)
  have vl (i : Fin k) (s : I) : G.vertical i 0 s = a := by
    rw [G.vertical_boundary i 0 (Or.inl rfl)]
    change H (_, G.t 0) = a
    exact (congrArg (fun u : I => H (_, u)) G.first).trans (H.source _)
  have vr (i : Fin k) (s : I) : G.vertical i (Fin.last k) s = b := by
    rw [G.vertical_boundary i _ (Or.inr rfl)]
    change H (_, G.t (Fin.last k)) = b
    exact (congrArg (fun u : I => H (_, u)) G.last).trans (H.target _)
  have hv (i : Fin k) (j : Fin (k + 1)) : T.admissible (G.vertical i j) := by
    by_cases h₀ : j = 0
    · subst j
      rw [constant_cast _ (left i.castSucc) (left i.succ) (vl i)]
      exact admissible_cast T _ _ _ (T.constant a)
    by_cases h₁ : j = Fin.last k
    · subst j
      rw [constant_cast _ (right i.castSucc) (right i.succ) (vr i)]
      exact admissible_cast T _ _ _ (T.constant b)
    exact T.affine _ (G.vertical_interior i j h₀ h₁)
  let h (i : Fin (k + 1)) (j : Fin k) := T.value (G.horizontal i j) (hh i j)
  let v (i : Fin k) (j : Fin (k + 1)) := T.value (G.vertical i j) (hv i j)
  have hcell (i j : Fin k) :
      h i.castSucc j ≫ v i j.succ = v i j.castSucc ≫ h i.succ j := by
    dsimp only [h, v]
    rw [← T.value_concat, ← T.value_concat]
    apply T.local_value _ _ _ _ (G.cell i j)
    · rw [Path.trans_range]
      exact union_subset (G.horizontal_lower i j) (G.vertical_right i j)
    · rw [Path.trans_range]
      exact union_subset (G.vertical_left i j) (G.horizontal_upper i j)
  let R (i : Fin (k + 1)) := comp_list k (fun j => F (z i j)) (h i)
  let norm (i : Fin (k + 1)) :=
    eqToHom (congrArg F (left i).symm) ≫ R i ≫ eqToHom (congrArg F (right i))
  have hnorm (i : Fin k) : norm i.castSucc = norm i.succ := by
    have hchain : R i.castSucc ≫ v i (Fin.last k) = v i 0 ≫ R i.succ :=
      comp_list_chain_commute _ _ _ _ _ (hcell i)
    have hl := value_constant_path T _ (left i.castSucc) (left i.succ) (vl i) (hv i 0)
    have hr := value_constant_path T _ (right i.castSucc) (right i.succ) (vr i) (hv i _)
    change v i 0 = _ at hl
    change v i (Fin.last k) = _ at hr
    rw [hl, hr] at hchain
    have hh := congrArg (fun f =>
      eqToHom (congrArg F (left i.castSucc).symm) ≫ f ≫ eqToHom (congrArg F (right i.succ)))
      hchain
    simpa only [norm, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.id_comp,
      Category.comp_id, eqToHom_refl] using hh
  have hall (i : Fin (k + 1)) : norm 0 = norm i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (hnorm i)
  have hboundary (i : Fin (k + 1)) (hi : i = 0 ∨ i = Fin.last k)
      (r : Path a b) (hr : T.admissible r)
      (he : row H (G.t i) = r.cast (H.source _) (H.target _)) :
      norm i = T.value r hr := by
    let rr := row H (G.t i)
    have hrr : T.admissible rr := by
      change T.admissible (row H (G.t i))
      rw [he]
      exact admissible_cast T r _ _ hr
    have hR : R i = T.value (rr.subpath (G.t 0) (G.t (Fin.last k))) (T.subpath rr hrr _ _) := by
      rw [← value_subdivision T rr hrr G.t G.strictMono.monotone]
      apply P202.Topology.VanKampenProof.comp_list_congr
      intro j
      exact value_congr T (G.horizontal_boundary i j hi) _ _
    have hpath : rr.subpath (G.t 0) (G.t (Fin.last k)) = r.cast (left i) (right i) := by
      ext s
      change rr (Icc.convexComb (G.t 0) (G.t (Fin.last k)) s) = r s
      rw [G.first, G.last, Icc.convexComb_zero_one]
      exact congrArg (fun p' : Path (H (G.t i, 0)) (H (G.t i, 1)) => p' s) he
    have hvR : R i = eqToHom (congrArg F (left i)) ≫ T.value r hr ≫
        eqToHom (congrArg F (right i).symm) := by
      rw [hR]
      exact (value_congr T hpath _ (admissible_cast T r _ _ hr)).trans
        (value_cast T r (left i) (right i) hr (admissible_cast T r _ _ hr))
    simp [norm, hvR]
  exact (hboundary 0 (Or.inl rfl) p hp row₀).symm.trans
    ((hall _).trans (hboundary _ (Or.inr rfl) q hq row₁))

theorem pathAssignment_descends : PathAssignmentDescends.{u,v,w,w₁} := by
  classical
  intro n M _ S g ι U hU hcover A _ F T a b
  have hex (c : Path.Homotopic.Quotient a b) :
      ∃ p : Path a b, T.admissible p ∧ Path.Homotopic.Quotient.mk p = c := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    obtain ⟨p, hp, hh⟩ := admissible_rep T q
    exact ⟨p, hp, Path.Homotopic.Quotient.eq.mpr hh.symm⟩
  choose p hp hclass using hex
  refine ⟨fun c => T.value (p c) (hp c), ?_⟩
  intro q hq
  let c := Path.Homotopic.Quotient.mk q
  have hh := Path.Homotopic.Quotient.eq.mp (hclass c)
  obtain ⟨H⟩ := hh
  obtain ⟨k, _, ⟨G⟩⟩ := replacementGrid_exists g U hU hcover H
  exact value_homotopic T (hp c) hq H G

end Assignment

end Geo0702.Holonomy.PathReplacements
