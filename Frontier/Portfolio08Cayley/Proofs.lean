module

public import Frontier.Portfolio08Cayley.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
namespace Frontier.Portfolio08Cayley
open Frontier.Review02Levine Frontier.RudolphSmooth Set Complex Filter
open scoped ContDiff Topology

variable {z : ℂ} {p : Plane} {x : E} {F : Plane → Ambient}

@[simp] lemma decode_code (y : Ambient) : decode (code y) = y := by
  ext <;> simp [code,decode]

@[simp] lemma code_decode (y : E) : code (decode y) = y := by
  ext <;> simp [code,decode]

private lemma rpos (hx : x ≠ north) : 0 < radiusSq (x-north) := by
  unfold radiusSq
  have h := sub_ne_zero.mpr hx
  by_cases ha : (x - north).1 = 0
  · have hb : (x-north).2 ≠ 0 := fun hb => h (Prod.ext ha hb)
    exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr hb)
  exact add_pos_of_pos_of_nonneg (normSq_pos.mpr ha) (normSq_nonneg _)

private lemma radial (a : ℝ) (x : E) : radiusSq (a • x) = a^2 * radiusSq x := by
  simp [radiusSq, normSq_apply]
  ring

private lemma rturn (hx : x ≠ north) :
    radiusSq (turn x - north) = 4 / radiusSq (x - north) := by
  rw [turn,add_sub_cancel_left,radial]
  have := rpos hx
  field_simp
  ring

@[simp] lemma twice (x : E) : turn (turn x) = x := by
  by_cases h : x = north
  · simp [h,turn]
  have he : 2 / radiusSq (turn x - north) * (2 / radiusSq (x - north)) = 1 := by
    rw [rturn h]
    have := rpos h
    field_simp
    ring
  have hf : turn x - north = (2 / radiusSq (x-north)) • (x-north) := add_sub_cancel_left _ _
  rw [hf] at he
  change north + (2 / radiusSq (turn x - north)) • (turn x - north) = x
  rw [show turn x - north = (2 / radiusSq (x-north)) • (x-north) from add_sub_cancel_left _ _,smul_smul,he,one_smul,
    add_sub_cancel]

lemma turn_ne (hx : x ≠ north) : turn x ≠ north := by
  intro h
  have ht := congrArg turn h
  rw [twice, show turn north = north by simp [turn]] at ht
  exact hx ht

private lemma radius (hx : x ≠ north) :
    radiusSq (turn x) = 1 + 4*x.1.re / radiusSq (x - north) := by
  have ht (y : E) : radiusSq y = radiusSq (y-north) + 2*y.1.re - 1 := by
    simp [radiusSq,north,normSq_apply]
    ring
  rw [ht (turn x),rturn hx]
  have hh : (turn x).1.re = 1 + 2 / radiusSq (x-north) * (x.1.re-1) := by
    simp [turn,north]
  rw [hh]
  have := rpos hx
  field_simp
  ring

private lemma code_ne {y : Ambient} (hy : 0 ≤ y.1) : code y ≠ north := by
  intro h
  have he := congrArg (fun p : E => p.1.re) h
  simp [code,north] at he
  linarith

private lemma stdne (hz : z ≠ 1) : standard z ≠ north := fun h => hz (congrArg Prod.fst h)

private lemma axis (z : ℂ) : code (standardPlane (up z)) = turn (standard z) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [up,standardPlane,line,code,standard,turn,north]

private lemma recover (z : ℂ) : down (up z) = z := by
  rw [down,project,axis,twice]
  rfl

private lemma stdproj (p : Plane) : standard (down p) = project (standardPlane p) := by
  exact Prod.ext rfl (by simp [project,turn,north,standardPlane,standard,line,code])

private lemma recover' (p : Plane) : up (down p) = p := by
  have h := axis (down p)
  rw [stdproj,project,twice] at h
  have h' := congrArg decode h
  rw [decode_code,decode_code] at h'
  exact Prod.ext (congrArg (fun t : Ambient => t.1) h') (congrArg (fun t : Ambient => t.2.1) h')

private lemma down_ne (hp : 0 ≤ p.1) : down p ≠ 1 := by
  intro h
  have he := stdproj p
  rw [h] at he
  exact turn_ne (code_ne (y := standardPlane p) hp) he.symm

private lemma signs (hz : z ≠ 1) : (0 ≤ (up z).1 ↔ z ∈ disk2) ∧
    ((up z).1 = 0 ↔ z ∈ circle1) := by
  let d := radiusSq (standard z - north)
  have hd : 0 < d := rpos (stdne hz)
  have he : (up z).1 * d = 1 - ‖z‖^2 := by
    have he' : d = (z.re - 1)^2 + z.im^2 := by
      simp [d,radiusSq,north,standard,normSq_apply]
      ring
    have h : (up z).1 = -(1 + 2 / d * (z.re-1)) := by simp [up,turn,north,standard,d]
    rw [h,Complex.sq_norm, normSq_apply]
    field_simp
    rw [he']
    ring
  change (0 ≤ (up z).1 ↔ ‖z‖ ≤ 1) ∧ ((up z).1 = 0 ↔ ‖z‖ = 1)
  have := norm_nonneg z
  constructor
  · rw [← mul_nonneg_iff_of_pos_right hd,he]
    constructor <;> intro h <;> nlinarith
  rw [← mul_eq_zero_iff_left hd.ne',mul_comm,he]
  constructor <;> intro h <;> nlinarith

theorem coordinates : Coordinates_Stmt := by
  refine ⟨fun z hz => ⟨recover z,signs hz⟩,?_,?_,?_⟩
  · intro k s
    have he := down_ne (p := (0,s)) le_rfl
    exact ⟨(signs he).2.mp (by rw [recover']),he,by rw [rim,ite_eq_right he,recover']⟩
  · intro z
    by_cases h : z = 1
    · simp [h,rim,standard,north]
    rw [rim,ite_eq_right h]
    change project (standardPlane (up z)) = standard z
    rw [project,axis,twice]
  · intro z
    by_cases h : z = 1
    · simp [h,disk,standard,north]
    rw [disk,ite_eq_right h,project,axis,twice]

@[local fun_prop] private lemma rs : ContDiff ℝ ∞ Complex.re := reCLM.contDiff
@[local fun_prop] private lemma ims : ContDiff ℝ ∞ Complex.im := imCLM.contDiff
@[local fun_prop] private lemma crs : ContDiff ℝ ∞ Complex.ofReal := ofRealCLM.contDiff
@[local fun_prop] private lemma cs : ContDiff ℝ ∞ code := by unfold code; fun_prop
@[local fun_prop] private lemma ds : ContDiff ℝ ∞ decode := by unfold decode; fun_prop
@[local fun_prop] private lemma ss : ContDiff ℝ ∞ standard := by unfold standard; fun_prop
private lemma rad : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  simp only [normSq_apply]
  fun_prop

private lemma ts (h : x ≠ north) : ContDiffAt ℝ ∞ turn x := by
  have hr : ContDiffAt ℝ ∞ (fun y => radiusSq (y - north)) x :=
    rad.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  exact contDiffAt_const.add ((contDiffAt_const.div hr (rpos h).ne').smul
    (contDiffAt_id.sub contDiffAt_const))

private lemma us (hz : z ≠ 1) : ContDiffAt ℝ ∞ up z := by
  have hh := (ts (stdne hz)).comp z ss.contDiffAt
  exact ((rs.contDiffAt.comp z hh.fst).neg).prodMk ((ims.contDiffAt.comp z hh.fst).neg)

private lemma ps {y : Ambient} (hy : code y ≠ north) : ContDiffAt ℝ ∞ project y :=
  (ts hy).comp y cs.contDiffAt

private lemma escape (R : ℝ) : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 1 → R ≤ ‖up w‖ := by
  let M := (|R|+1)^2 + |R|^2
  have hM : 0 < M := by unfold M; positivity
  have hc : Continuous (fun w => radiusSq (standard w - north)) :=
    rad.continuous.comp (ss.continuous.sub continuous_const)
  have he : ∀ᶠ w in 𝓝 (1:ℂ), radiusSq (standard w - north) < 4/M :=
    hc.continuousAt.eventually (gt_mem_nhds (by
      change radiusSq (standard 1 - north) < _
      rw [show standard 1 = north from rfl,sub_self,show radiusSq 0 = 0 by simp [radiusSq]]
      positivity))
  filter_upwards [he] with w hw hn
  have hpos := rpos (stdne hn)
  have gt : M < 4 / radiusSq (standard w - north) :=
    (lt_div_iff₀ hpos).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hw)
  rw [← rturn (stdne hn),← axis] at gt
  have hr : radiusSq (code (standardPlane (up w)) - north) =
      (-(up w).1-1)^2 + (up w).2^2 := by
    simp [radiusSq,code,standardPlane,line,north,normSq_apply]
    ring
  rw [hr] at gt
  by_contra! hlt
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hlt
  have ha := abs_lt.mp (hlt.1.trans_le (le_abs_self R))
  have hb := abs_lt.mp (hlt.2.trans_le (le_abs_self R))
  unfold M at gt
  nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < |R| + (up w).1 + 2 by linarith),
    mul_pos (sub_pos.mpr hb.2) (show 0 < |R| + (up w).2 by linarith)]

private lemma atNorth (hr : ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → F p = standardPlane p) :
    disk F =ᶠ[𝓝 (1:ℂ)] standard := by
  obtain ⟨R,hR⟩ := hr
  filter_upwards [escape R] with w hw
  by_cases h : w = 1
  · simp [disk,h,standard,north]
  rw [disk,ite_eq_right h,hR _ (hw h),project,axis,twice]

private def raw (F : Plane → Ambient) : ℂ → E := project ∘ F ∘ up

private lemma away (F : Plane → Ambient) (h : z ≠ 1) : disk F =ᶠ[𝓝 z] raw F := by
  filter_upwards [isOpen_ne.mem_nhds h] with w hw
  exact ite_eq_right (show w ≠ 1 from hw)

private lemma position (y : Ambient) (hy : 0 ≤ y.1) : project y ∈ ball4 ∧
    (project y ∈ sphere3 ↔ y.1 = 0) ∧ project y ≠ north := by
  have hp := code_ne hy
  have hu := rpos hp
  refine ⟨?_,?_,turn_ne hp⟩
  · change radiusSq (turn (code y)) ≤ 1
    rw [radius hp,show (code y).1.re = -y.1 by simp [code]]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
  · change radiusSq (turn (code y)) = 1 ↔ _
    rw [radius hp,show (code y).1.re = -y.1 by simp [code]]
    simp [hu.ne']

private lemma basic {k : ℝ → Space} (hf : Topology.IsEmbedding F)
    (hr : ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → F p = standardPlane p)
    (pos : ∀ p, 0 < p.1 ↔ 0 < (F p).1) (neg : ∀ p, p.1 < 0 ↔ (F p).1 < 0)
    (collar : ∃ ε : ℝ, 0 < ε ∧ ∀ (s x : ℝ), |s| < ε → F (s,x) = (s,k x)) :
    Proper (rim k) (disk F) := by
  have hp (z) (hz : z ∈ disk2) (hne : z ≠ 1) : 0 ≤ (F (up z)).1 :=
    not_lt.mp (mt (neg _).mpr (not_lt.mpr ((signs hne).1.mpr hz)))
  have h0 : disk F 1 = north := by simp [disk]
  have hn (z) (hz : z ∈ disk2) (hne : z ≠ 1) : disk F z ≠ north :=
    by rw [disk,ite_eq_right hne]; exact (position _ (hp z hz hne)).2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    by_cases h : z = 1
    · subst z
      exact (ss.continuous.continuousAt.congr (atNorth hr).symm).continuousWithinAt
    have hfc : ContinuousAt (F ∘ up) z := hf.continuous.continuousAt.comp (us h).continuousAt
    have hc : ContinuousAt (raw F) z := (ps (code_ne (hp z hz h))).continuousAt.comp (f := F ∘ up) hfc
    exact (hc.congr (away F h).symm).continuousWithinAt
  · intro z hz w hw eq
    by_cases h : z = 1
    · subst z
      by_contra h'
      exact hn w hw (Ne.symm h') (eq.symm.trans h0)
    by_cases h' : w = 1
    · subst w
      exact (hn z hz h (eq.trans h0)).elim
    rw [disk, disk,ite_eq_right h,ite_eq_right h',project,project] at eq
    have hh := congrArg (decode ∘ turn) eq
    simp only [Function.comp_apply,twice,decode_code] at hh
    exact (recover z).symm.trans ((congrArg down (hf.injective hh)).trans (recover w))
  · intro z hz
    by_cases h : z = 1
    · subst z; rw [h0]; simp [ball4,radiusSq,north]
    rw [disk,ite_eq_right h]; exact (position _ (hp z hz h)).1
  · intro z hz
    by_cases h : z = 1
    · subst z; rw [h0]; simp [sphere3,circle1,radiusSq,north]
    rw [disk,ite_eq_right h,(position _ (hp z hz h)).2.1,← (signs h).2]
    have h1 := hp z hz h
    have h2 := (signs h).1.mpr hz
    exact ⟨fun he => le_antisymm (not_lt.mp (mt (pos _).mp (not_lt.mpr he.le))) h2,
      fun he => le_antisymm (not_lt.mp (mt (pos _).mpr (not_lt.mpr he.le))) h1⟩
  · intro z hz
    by_cases h : z = 1
    · simp [h,disk,rim]
    obtain ⟨ε,hε,hc⟩ := collar
    have hu : (up z).1 = 0 := (signs h).2.mpr hz
    have he : F (up z) = ((up z).1,k (up z).2) := hc (up z).1 (up z).2 (by rwa [hu,abs_zero])
    rw [disk,rim,ite_eq_right h,ite_eq_right h,he]

private lemma left {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (a : V → W) (b : W → V)
    (h : Function.LeftInverse b a) {z : V} (ha : ContDiffAt ℝ ∞ a z)
    (hb : ContDiffAt ℝ ∞ b (a z)) : Function.Injective (fderiv ℝ a z) := by
  have he := fderiv_comp z (hb.differentiableAt (by simp)) (ha.differentiableAt (by simp))
  rw [show b ∘ a = id from funext h,fderiv_id] at he
  intro v w hv
  exact (show v = _ from DFunLike.congr_fun he v).trans
    ((congrArg (fderiv ℝ b (a z)) hv).trans (DFunLike.congr_fun he w).symm)

private lemma good (hf : Continuous F) (neg : ∀ p, p.1 < 0 ↔ (F p).1 < 0)
    (hz : z ∈ disk2) (hn : z ≠ 1) :
    ∀ᶠ w in 𝓝 z, w ≠ 1 ∧ code (F (up w)) ≠ north := by
  have hh : (code ∘ F ∘ up) z ≠ north :=
    code_ne (not_lt.mp (mt (neg _).mpr (not_lt.mpr ((signs hn).1.mpr hz))))
  have hc : ContinuousAt (code ∘ F ∘ up) z :=
    (cs.continuous.comp hf).continuousAt.comp (us hn).continuousAt
  exact (eventually_ne_nhds hn).and (hc.eventually (isOpen_ne.mem_nhds hh))

private lemma sm {k : ℝ → Space} (hf : ContDiff ℝ ∞ F)
    (hi : ∀ p, Function.Injective (fderiv ℝ F p))
    (neg : ∀ p, p.1 < 0 ↔ (F p).1 < 0)
    (hr : ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → F p = standardPlane p)
    (h : Proper (rim k) (disk F)) : Disk (rim k) (disk F) := by
  have hc (w : ℂ) (hw : w ≠ 1) (hcod : code (F (up w)) ≠ north) :
      ContDiffAt ℝ ∞ (disk F) w :=
    ((ps hcod).comp w (hf.contDiffAt.comp w (us hw))).congr_of_eventuallyEq (away F hw)
  refine ⟨?_,h.2.1,?_,h.2.2.1,h.2.2.2.1,EqOn.image_eq h.2.2.2.2⟩
  · let S := {w | ContDiffAt ℝ ∞ (disk F) w}
    refine ⟨interior S,isOpen_interior,?_,isOpen_interior.contDiffOn_iff.mpr
      (fun _ hw => interior_subset hw)⟩
    intro z hz
    rw [mem_interior_iff_mem_nhds]
    by_cases hn : z = 1
    · subst z
      obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp (show {z | disk F z = standard z} ∈ 𝓝 1 from atNorth hr)
      exact mem_of_superset (ho.mem_nhds h1) fun w hw =>
        ss.contDiffAt.congr_of_eventuallyEq (mem_of_superset (ho.mem_nhds hw) hU)
    filter_upwards [good hf.continuous neg hz hn] with w hw using hc w hw.1 hw.2
  intro z hz
  by_cases hn : z = 1
  · subst z
    rw [(atNorth hr).fderiv_eq]
    exact left standard Prod.fst (fun _ => rfl) ss.contDiffAt contDiff_fst.contDiffAt
  have hcod := (good hf.continuous neg hz hn).self_of_nhds.2
  have hu := us hn
  have hc := ps hcod
  have hd : ContDiffAt ℝ ∞ down (up z) := by
    have hn' : code (standardPlane (up z)) ≠ north := by
      rw [axis]; exact turn_ne (stdne hn)
    exact ((ps hn').comp (up z) (show ContDiffAt ℝ ∞ standardPlane _ by
      unfold standardPlane line; fun_prop)).fst
  have iu := left up down recover hu hd
  have ip := left project (decode ∘ turn) (by intro y; simp [project]) hc
    (ds.contDiffAt.comp _ (ts (turn_ne hcod)))
  rw [(away F hn).fderiv_eq]
  change Function.Injective (fderiv ℝ (project ∘ (F ∘ up)) z)
  have hfd := hf.differentiable (by simp) (up z)
  have hud := hu.differentiableAt (by simp)
  rw [fderiv_comp z (hc.differentiableAt (by simp)) (hfd.comp z hud),fderiv_comp z hfd hud]
  exact ip.comp ((hi _).comp iu)

theorem smooth : Smooth_Stmt := by
  rintro k ⟨F,hf,hr,pos,neg,hc,hs,hi⟩
  have h := basic hf hr pos neg hc
  exact ⟨disk F,sm hs hi neg hr h,h,atNorth hr⟩

theorem surgery : Surgery_Stmt := by
  intro k hk
  obtain ⟨d,hd,-⟩ := smooth k hk
  obtain ⟨d',e,r,n,-,h,all⟩ := RudolphZeroSurgery.surgery _ _ hd
  exact ⟨d',e,r,n.1,h,h.pos,all⟩

private def rawChart : OpenPartialHomeomorph E Ambient where
  toFun := decode
  invFun := code
  source := univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' y _ := code_decode y
  right_inv' y _ := decode_code y
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := ds.continuous.continuousOn
  continuousOn_invFun := cs.continuous.continuousOn

private def inversion : OpenPartialHomeomorph E E where
  toFun := turn
  invFun := turn
  source := {north}ᶜ
  target := {north}ᶜ
  map_source' _ h := turn_ne h
  map_target' _ h := turn_ne h
  left_inv' y _ := twice y
  right_inv' y _ := twice y
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun _ hy := (ts hy).continuousAt.continuousWithinAt
  continuousOn_invFun _ hy := (ts hy).continuousAt.continuousWithinAt

private lemma punctured (F : Plane → Ambient) (x : E) (hx : x ≠ north)
    (he : decode (turn x) ≠ F (-1,0)) :
    x ∈ disk F '' univ ↔ decode (turn x) ∈ range F := by
  constructor
  · rintro ⟨z,-,rfl⟩
    by_cases h : z = 1
    · exact (hx (by simp [disk,h])).elim
    exact ⟨up z, by rw [disk,ite_eq_right h,project,twice,decode_code]⟩
  rintro ⟨p,hp⟩
  have hn : down p ≠ 1 := by
    intro h
    have heq : p = (-1,0) := by
      rw [← recover' p,h]
      norm_num [up,turn,north,standard]
    exact he (hp.symm.trans (congrArg F heq))
  refine ⟨down p,trivial,?_⟩
  rw [disk,ite_eq_right hn,recover',hp,project,code_decode,twice]

theorem flat : Flat_Stmt := by
  rintro k ⟨F,hf,hr,pos,neg,hc,hs⟩
  have hp := atNorth hr
  refine ⟨disk F,basic hf hr pos neg hc,hp,?_⟩
  intro z hz
  by_cases h : z = 1
  · subst z
    obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp (show {z | disk F z = standard z} ∈ 𝓝 1 from hp)
    refine ⟨U,ho,h1,rawChart.restrOpen (Prod.fst ⁻¹' U) (ho.preimage continuous_fst),?_,?_⟩
    · exact ⟨trivial, by change (disk F 1).1 ∈ U; simpa [disk,north]⟩
    intro y hy
    change y ∈ disk F '' U ↔ decode y ∈ range standardPlane
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [show disk F w = standard w from hU hw]
      exact ⟨(-w.re,-w.im),by simp [decode,standard,standardPlane,line]⟩
    · rintro ⟨p,hp⟩
      have he : y = code (standardPlane p) := by rw [hp,code_decode]
      refine ⟨y.1,hy.2,?_⟩
      rw [show disk F y.1 = standard y.1 from hU hy.2,he]
      simp [code,standard,standardPlane,line]
  obtain ⟨e,he,hs'⟩ := hs (up z)
  let f := inversion.trans (rawChart.trans (e.restrOpen {F (-1,0)}ᶜ isOpen_compl_singleton))
  have hd : disk F z ≠ north := by
    rw [disk,ite_eq_right h]
    exact turn_ne (code_ne (not_lt.mp (mt (neg _).mpr (not_lt.mpr ((signs h).1.mpr hz)))))
  refine ⟨univ,isOpen_univ,trivial,f,?_,?_⟩
  · have hh : decode (turn (disk F z)) = F (up z) := by
      rw [disk,ite_eq_right h,project,twice,decode_code]
    change disk F z ≠ north ∧ turn (disk F z) ∈ rawChart.source ∧
      decode (turn (disk F z)) ∈ e.source ∧ decode (turn (disk F z)) ≠ F (-1,0)
    rw [hh]
    refine ⟨hd,trivial,he,fun eq => ?_⟩
    have he' := congrArg Prod.fst (hf.injective eq)
    have h0 := (signs h).1.mpr hz
    simp at he'
    linarith
  intro y hy
  exact (punctured F y hy.1 hy.2.2.2).trans (hs' _ hy.2.2.1)

end Frontier.Portfolio08Cayley
