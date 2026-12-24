import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

open Set Filter D12Complex
open scoped Topology

namespace YeChenExp

private theorem zero_mem_unitDisk : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one

private theorem isOpen_unitDisk : IsOpen unitDisk := Metric.isOpen_ball

private theorem holomorphic_comp {A B : Set ℂ} {f g : ℂ → ℂ}
    (hg : HolomorphicOn B g) (hf : HolomorphicOn A f) (hm : MapsTo f A B) :
    HolomorphicOn A (g ∘ f) :=
  ⟨hf.1, fun z hz => (hg.2 _ (hm hz)).comp z (hf.2 z hz)⟩

private theorem pair_symm {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair A B f g) : BiholomorphicPair B A g f :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

private theorem pair_comp {A B C : Set ℂ} {f fi g gi : ℂ → ℂ}
    (hg : BiholomorphicPair B C g gi) (hf : BiholomorphicPair A B f fi) :
    BiholomorphicPair A C (g ∘ f) (fi ∘ gi) := by
  rcases hg with ⟨hg, hgi, mg, mgi, lg, rg⟩
  rcases hf with ⟨hf, hfi, mf, mfi, lf, rf⟩
  refine ⟨holomorphic_comp hg hf mf, holomorphic_comp hfi hgi mgi,
    mg.comp mf, mfi.comp mgi, ?_, ?_⟩
  · intro z hz
    change fi (gi (g (f z))) = z
    rw [lg (mf hz), lf hz]
  · intro z hz
    change g (f (fi (gi z))) = z
    rw [rf (mgi hz), rg hz]

private theorem deriv_eq_of_eqOn_open {A : Set ℂ} {f g : ℂ → ℂ}
    {z : ℂ} (ho : IsOpen A) (hz : z ∈ A) (he : EqOn f g A) :
    deriv f z = deriv g z :=
  (Filter.eventuallyEq_iff_exists_mem.mpr ⟨A, ho.mem_nhds hz, he⟩).deriv_eq

private theorem pair_deriv_mul {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair A B f g) {z : ℂ} (hz : z ∈ A) :
    deriv g (f z) * deriv f z = 1 := by
  have he : deriv (g ∘ f) z = deriv id z :=
    deriv_eq_of_eqOn_open h.1.1 hz h.2.2.2.2.1
  rw [deriv_comp z (h.2.1.2 _ (h.2.2.1 hz)) (h.1.2 z hz), deriv_id] at he
  exact he

private theorem pair_norm_deriv_mul {A B : Set ℂ} {f g : ℂ → ℂ}
    (h : BiholomorphicPair A B f g) {z : ℂ} (hz : z ∈ A) :
    ‖deriv g (f z)‖ * ‖deriv f z‖ = 1 := by
  rw [← norm_mul, pair_deriv_mul h hz, norm_one]

theorem isRiemannComponent_of_domain : Specs.YeChenExp.Disk.isRiemannComponent_of_domain_type := by
  intro U x ho hs hp hx
  refine ⟨ho, hx, ?_⟩
  rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx]
  exact ⟨hs, hp⟩

theorem normalized_riemann_pair : Specs.YeChenExp.Disk.normalized_riemann_pair_type := by
  intro U x hU
  rcases hU with ⟨ho, hx, hs, hp⟩
  have hxc := mem_connectedComponentIn hx
  have hd : IsDomain (connectedComponentIn U x) :=
    ⟨⟨x, hxc⟩, ho.connectedComponentIn, isPreconnected_connectedComponentIn⟩
  obtain ⟨φ, ⟨⟨ψ, hpair⟩, hφ, t, ht, hderiv⟩, _⟩ :=
    RiemannMapping.normalized_riemann_mapping _ hd hs hp x hxc
  have hψ : ψ 0 = x := by
    rw [← hφ]
    exact hpair.2.2.2.2.1 hxc
  have hproduct := pair_deriv_mul hpair hxc
  rw [hφ, hderiv] at hproduct
  have hψ' : deriv ψ 0 = ((t⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left hproduct
  have hex : ∃ p : (ℂ → ℂ) × (ℂ → ℂ), IsNormalizedRiemannPair U x p.1 p.2 :=
    ⟨(ψ, φ), ⟨ho, hx, hs, hp⟩, pair_symm hpair, hψ, t⁻¹, inv_pos.mpr ht, hψ'⟩
  change IsNormalizedRiemannPair U x (normalizedRiemannPair U x).1 (normalizedRiemannPair U x).2
  unfold normalizedRiemannPair
  unfold Specs.YeChenExp.Geometry.normalizedRiemannPair
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem riemann_pair_rotation : Specs.YeChenExp.Disk.riemann_pair_rotation_type := by
  intro U x ψ₁ φ₁ ψ₂ φ₂ h₁ h₂ hψ₁ hψ₂
  have h : BiholomorphicPair unitDisk unitDisk (φ₁ ∘ ψ₂) (φ₂ ∘ ψ₁) :=
    pair_comp (pair_symm h₁) h₂
  have hφ₁ : φ₁ x = 0 := by
    rw [← hψ₁]
    exact h₁.2.2.2.2.1 zero_mem_unitDisk
  have h0 : (φ₁ ∘ ψ₂) 0 = 0 := by simp [hψ₂, hφ₁]
  obtain ⟨c, hc, e⟩ := DiskAutomorphisms.rotation_of_pair_fix_zero h h0
  refine ⟨c, hc, ?_, ?_⟩
  · intro z hz
    change ψ₂ z = ψ₁ (c * z)
    have he : (φ₁ ∘ ψ₂) z = c * z := e hz
    rw [← he]
    exact (h₁.2.2.2.2.2 (h₂.2.2.1 hz)).symm
  · intro y hy
    have he := e (h₂.2.2.2.1 hy)
    simpa only [Function.comp_apply, h₂.2.2.2.2.2 hy] using he

theorem conformalRadius_eq_norm_deriv : Specs.YeChenExp.Disk.conformalRadius_eq_norm_deriv_type := by
  intro U x ψ φ hU hp h0
  obtain ⟨_, hq, hq0, _⟩ := normalized_riemann_pair hU
  obtain ⟨c, hc, he, _⟩ := riemann_pair_rotation hp hq h0 hq0
  change ‖deriv (normalizedRiemannPair U x).1 0‖ = ‖deriv ψ 0‖
  have he' := deriv_eq_of_eqOn_open isOpen_unitDisk zero_mem_unitDisk he
  have hl : HasDerivAt (fun z : ℂ => c * z) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have hd := hp.1.2 0 zero_mem_unitDisk
  have hd' : HasDerivAt (fun z : ℂ => ψ (c * z)) (deriv ψ 0 * c) 0 :=
    (show HasDerivAt ψ (deriv ψ 0) (c * 0) by simpa using hd.hasDerivAt).comp 0 hl
  rw [he', hd'.deriv, norm_mul, hc, mul_one]

theorem conformalRadius_pos : Specs.YeChenExp.Disk.conformalRadius_pos_type := by
  intro U x hU
  obtain ⟨_, _, _, r, hr, hd⟩ := normalized_riemann_pair hU
  change 0 < ‖deriv (normalizedRiemannPair U x).1 0‖
  simpa [hd, abs_of_pos hr] using hr

private theorem rotation_pair {c : ℂ} (hc : ‖c‖ = 1) :
    BiholomorphicPair unitDisk unitDisk (fun z => c * z) (fun z => c⁻¹ * z) := by
  have hci : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  have hn : c ≠ 0 := by
    intro he
    simp [he] at hc
  have h := Schwarz.rotation_converse c hc
  have hi := Schwarz.rotation_converse c⁻¹ hci
  refine ⟨h.1, hi.1, h.2.1, hi.2.1, ?_, ?_⟩
  · intro z _
    simp [hn]
  · intro z _
    simp [hn]

private theorem pair_congr_left {A B : Set ℂ} {f g f' : ℂ → ℂ}
    (h : BiholomorphicPair A B f g) (he : EqOn f' f A) :
    BiholomorphicPair A B f' g := by
  refine ⟨⟨h.1.1, ?_⟩, h.2.1, ?_, h.2.2.2.1, ?_, ?_⟩
  · intro z hz
    exact (h.1.2 z hz).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.1.1.mem_nhds hz) he)
  · intro z hz
    rw [he hz]
    exact h.2.2.1 hz
  · intro z hz
    rw [he hz]
    exact h.2.2.2.2.1 hz
  · intro z hz
    rw [he (h.2.2.2.1 hz)]
    exact h.2.2.2.2.2 hz

theorem conformalRadius_covariance : Specs.YeChenExp.Disk.conformalRadius_covariance_type := by
  intro U V x f hU hV ⟨g, hf⟩
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hU
  have h := pair_comp hf hp
  have h0 : (f ∘ (normalizedRiemannPair U x).1) 0 = f x := congrArg f hp0
  rw [conformalRadius_eq_norm_deriv hV h h0,
    deriv_comp 0 (hf.1.2 _ (hp.2.2.1 zero_mem_unitDisk)) (hp.1.2 _ zero_mem_unitDisk),
    hp0, norm_mul]
  rfl

private theorem radius_disk_conjugate {U V : Set ℂ} {x : ℂ} {f : ℂ → ℂ}
    (hU : IsRiemannComponent U x) (hV : IsRiemannComponent V (f x))
    (hf : HolomorphicOn (connectedComponentIn U x) f)
    (mf : MapsTo f (connectedComponentIn U x) (connectedComponentIn V (f x))) :
    let F := (normalizedRiemannPair V (f x)).2 ∘ (f ∘ (normalizedRiemannPair U x).1)
    HolomorphicOn unitDisk F ∧ MapsTo F unitDisk unitDisk ∧ F 0 = 0 ∧
      ‖deriv F 0‖ * conformalRadius V (f x) = ‖deriv f x‖ * conformalRadius U x := by
  let p := normalizedRiemannPair U x
  let q := normalizedRiemannPair V (f x)
  change HolomorphicOn unitDisk (q.2 ∘ (f ∘ p.1)) ∧
    MapsTo (q.2 ∘ (f ∘ p.1)) unitDisk unitDisk ∧ (q.2 ∘ (f ∘ p.1)) 0 = 0 ∧
      ‖deriv (q.2 ∘ (f ∘ p.1)) 0‖ * ‖deriv q.1 0‖ = ‖deriv f x‖ * ‖deriv p.1 0‖
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hU
  obtain ⟨_, hq, hq0, _⟩ := normalized_riemann_pair hV
  have hp' : BiholomorphicPair unitDisk (connectedComponentIn U x) p.1 p.2 := hp
  have hq' : BiholomorphicPair unitDisk (connectedComponentIn V (f x)) q.1 q.2 := hq
  have hp0' : p.1 0 = x := hp0
  have hq0' : q.1 0 = f x := hq0
  have hfp := holomorphic_comp hf hp'.1 hp'.2.2.1
  have mfp := mf.comp hp'.2.2.1
  refine ⟨holomorphic_comp hq'.2.1 hfp mfp, hq'.2.2.2.1.comp mfp, ?_, ?_⟩
  · change q.2 (f (p.1 0)) = 0
    rw [hp0', ← hq0']
    exact hq'.2.2.2.2.1 zero_mem_unitDisk
  · rw [deriv_comp 0 (hq'.2.1.2 _ (mfp zero_mem_unitDisk)) (hfp.2 _ zero_mem_unitDisk),
      deriv_comp 0 (hf.2 _ (hp'.2.2.1 zero_mem_unitDisk)) (hp'.1.2 _ zero_mem_unitDisk),
      Function.comp_apply, hp0', norm_mul, norm_mul]
    have hprod := pair_norm_deriv_mul hq' zero_mem_unitDisk
    rw [hq0'] at hprod
    calc
      _ = (‖deriv q.2 (f x)‖ * ‖deriv q.1 0‖) *
          (‖deriv f x‖ * ‖deriv p.1 0‖) := by ring
      _ = _ := by rw [hprod, one_mul]

theorem conformalRadius_comp_le : Specs.YeChenExp.Disk.conformalRadius_comp_le_type := by
  intro U V x f hU hV hf mf
  obtain ⟨hF, mF, hF0, he⟩ := radius_disk_conjugate hU hV hf mf
  rw [← he]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Schwarz.norm_deriv_zero_le_one _ hF mF hF0)
    (conformalRadius_pos hV).le

theorem conformalRadius_comp_eq_iff : Specs.YeChenExp.Disk.conformalRadius_comp_eq_iff_type := by
  intro U V x f hU hV hf mf
  refine ⟨?_, fun h => (conformalRadius_covariance hU hV h).symm⟩
  intro he
  let p := normalizedRiemannPair U x
  let q := normalizedRiemannPair V (f x)
  let F := q.2 ∘ (f ∘ p.1)
  obtain ⟨hF, mF, hF0, hr⟩ := radius_disk_conjugate hU hV hf mf
  have hr' : ‖deriv F 0‖ * conformalRadius V (f x) = 1 * conformalRadius V (f x) :=
    hr.trans (he.trans (one_mul _).symm)
  have hd := mul_right_cancel₀ (conformalRadius_pos hV).ne' hr'
  obtain ⟨c, hc, hrot⟩ := Schwarz.rotation_of_norm_deriv_eq_one F hF mF hF0 hd
  obtain ⟨_, hp, _, _⟩ := normalized_riemann_pair hU
  obtain ⟨_, hq, _, _⟩ := normalized_riemann_pair hV
  have hp' : BiholomorphicPair unitDisk (connectedComponentIn U x) p.1 p.2 := hp
  have hq' : BiholomorphicPair unitDisk (connectedComponentIn V (f x)) q.1 q.2 := hq
  have hpair := pair_comp hq' (pair_comp (rotation_pair hc) (pair_symm hp'))
  refine ⟨_, pair_congr_left hpair ?_⟩
  intro z hz
  change f z = q.1 (c * p.2 z)
  rw [← hrot _ (hp'.2.2.2.1 hz)]
  change f z = q.1 (q.2 (f (p.1 (p.2 z))))
  rw [hp'.2.2.2.2.2 hz, hq'.2.2.2.2.2 (mf hz)]

theorem conformalRadius_lt_of_ssubset : Specs.YeChenExp.Disk.conformalRadius_lt_of_ssubset_type := by
  intro U V x hU hV hsub
  have hf : HolomorphicOn (connectedComponentIn U x) id :=
    ⟨hU.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩
  have hm : MapsTo id (connectedComponentIn U x) (connectedComponentIn V (id x)) := hsub.le
  have hle := conformalRadius_comp_le hU hV hf hm
  simp only [deriv_id, norm_one, one_mul, id_eq] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hd : ‖deriv id x‖ * conformalRadius U x = conformalRadius V (id x) := by
    simpa only [deriv_id, norm_one, one_mul, id_eq] using he
  obtain ⟨g, hg⟩ := (conformalRadius_comp_eq_iff hU hV hf hm).mp hd
  apply hsub.not_ge
  intro y hy
  have hgmem := hg.2.2.2.1 hy
  exact (hg.2.2.2.2.2 hy) ▸ hgmem

theorem conformalRadius_unitDisk : Specs.YeChenExp.Disk.conformalRadius_unitDisk_type := by
  intro a ha
  have hs : IsSimplyConnected unitDisk := by
    let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
    exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk))
  have hproper : unitDisk ≠ univ := by
    intro he
    have hone : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
    change (1 : ℂ) ∈ Metric.ball 0 1 at hone
    simp only [mem_ball_zero_iff, norm_one, lt_self_iff_false] at hone
  have hR := isRiemannComponent_of_domain isOpen_unitDisk hs hproper ha
  have hcomp := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn ha
  have hp : BiholomorphicPair unitDisk (connectedComponentIn unitDisk a)
      (DiskPhiInv a) (DiskPhi a) := by
    rw [hcomp]
    exact pair_symm (DiskAutomorphisms.phi_biholomorphicPair a ha)
  have h0 : DiskPhiInv a 0 = a := by simp [DiskPhiInv]
  rw [conformalRadius_eq_norm_deriv hR hp h0]
  have hnum := (hasDerivAt_id (0 : ℂ)).add_const a
  have hden := ((hasDerivAt_id (0 : ℂ)).const_mul (star a)).const_add (1 : ℂ)
  have hderiv : HasDerivAt (DiskPhiInv a) (1 - a * star a) 0 := by
    change HasDerivAt (fun z => (z + a) / (1 + star a * z)) (1 - a * star a) 0
    simpa using hnum.fun_div hden (by simp)
  rw [hderiv.deriv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_pos
  change a ∈ Metric.ball (0 : ℂ) 1 at ha
  have hh := mem_ball_zero_iff.mp ha
  nlinarith [norm_nonneg a]

end YeChenExp
